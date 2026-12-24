/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.Characters

/-!
# From incidence counts to a finite spectral sum

An edge joins two tagged positions. Both the index and the prime travel
with the endpoint, so the cardinality remembers all multiplicities.
Character orthogonality detects the residue condition exactly.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {b : ℕ} [NeZero b] {ι κ : Type*}

open scoped Classical in
/-- The allowed edges between tagged positions. -/
def incidences (S : Finset ι) (T : Finset κ) (P : Finset ℕ)
    (x : ι → ℝ) (y : κ → ℝ) (a : ι → ZMod b) (c : κ → ZMod b)
    (d : ℕ) (Q ε : ℝ) : Finset ((ι × ℕ) × (κ × ℕ)) :=
  ((S ×ˢ P) ×ˢ (T ×ˢ P)).filter (fun e =>
    Matches d (a e.1.1) (c e.2.1) e.1.2 e.2.2 ∧
    |(e.1.2 : ℝ) * x e.1.1 - e.2.2 * y e.2.1| ≤ ε * Q)

open scoped Classical in
/-- Weighted count after Fourier expansion of the location constraint. -/
def score (m d : ℕ) (x : ι → ℝ) (y : κ → ℝ) (a : ι → ZMod b) (c : κ → ZMod b)
    (r : ι × ℕ) (s : κ × ℕ) : ℝ :=
  if Matches d (a r.1) (c s.1) r.2 s.2 then
    b.totient * fejer m (pairLog x r - pairLog y s) else 0

omit [NeZero b] in
theorem score_nonneg (m d : ℕ) (x : ι → ℝ) (y : κ → ℝ) (a : ι → ZMod b) (c : κ → ZMod b)
    (r : ι × ℕ) (s : κ × ℕ) : 0 ≤ score m d x y a c r s := by
  classical
  unfold score
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (fejer_nonneg _ _)
  · exact le_rfl

/-- Exact identity before the application of any norm inequalities. -/
theorem spectral_identity (m d : ℕ) (S : Finset ι) (T : Finset κ) (P : Finset ℕ)
    (x : ι → ℝ) (y : κ → ℝ) (a : ι → ZMod b) (c : κ → ZMod b)
    (hc : ∀ j ∈ T, IsUnit (c j)) :
    (∑ χ : DirichletCharacter ℂ b, ∑ z ∈ grid m,
      pairSum S P x a χ d (time z) * conj (pairSum T P y c χ d (time z))) =
      ((∑ r ∈ S ×ˢ P, ∑ s ∈ T ×ˢ P, score m d x y a c r s : ℝ) : ℂ) := by
  classical
  simp_rw [pairSum, grid_series, Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  simp only [pairWeight]
  rw [← sum_mul, sum_residue_product d (hc s.1 (mem_product.mp hs).1)]
  unfold score
  split_ifs <;> simp

variable {S : Finset ι} {T : Finset κ} {P : Finset ℕ}
  {x : ι → ℝ} {y : κ → ℝ} {a : ι → ZMod b} {c : κ → ZMod b}
  {Y Q ε M : ℝ} {m : ℕ}

omit [NeZero b] in
theorem incidence_le_score (d : ℕ) (a : ι → ZMod b) (c : κ → ZMod b)
    (hQ : 0 < Q) (hY : 0 < Y) (hm : (m : ℝ) * ε ≤ 2 * Y)
    (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (hP : ∀ p ∈ P, Q ≤ (p : ℝ)) :
    ((incidences S T P x y a c d Q ε).card : ℝ) * (b.totient * (m : ℝ) ^ 2) ≤
      4 * ∑ r ∈ S ×ˢ P, ∑ s ∈ T ×ˢ P, score m d x y a c r s := by
  classical
  rw [← nsmul_eq_mul, ← sum_const, incidences, sum_filter, sum_product, mul_sum]
  refine sum_le_sum fun r hr => ?_
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  dsimp only
  split_ifs with h
  · obtain ⟨hi, hp⟩ := mem_product.mp hr
    obtain ⟨hj, hq⟩ := mem_product.mp hs
    rw [score, ite_eq_left h.1]
    have hk := kernel_large_on_edge hQ hY hm (hS.scale _ hi).1 (hT.scale _ hj).1
      (hP _ hp) (hP _ hq) h.2
    unfold pairLog
    rw [mul_left_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
  · exact mul_nonneg (by norm_num) (score_nonneg _ _ _ _ _ _ _ _)

/-- The count is controlled by a finite sum over characters and pairs of frequencies. -/
theorem incidence_le_spectrum (d : ℕ) (a : ι → ZMod b)
    (hc : ∀ j ∈ T, IsUnit (c j)) (hQ : 0 < Q) (hY : 0 < Y)
    (hm : (m : ℝ) * ε ≤ 2 * Y) (hS : Configuration S x Y M) (hT : Configuration T y Y M)
    (hP : ∀ p ∈ P, Q ≤ (p : ℝ)) :
    ((incidences S T P x y a c d Q ε).card : ℝ) * (b.totient * (m : ℝ) ^ 2) ≤
      4 * ∑ χ : DirichletCharacter ℂ b, ∑ z ∈ grid m,
        ‖labelSum S x a χ (time z)‖ * ‖labelSum T y c χ (time z)‖ *
          ‖primeSum P (χ ^ d)⁻¹ (time z)‖ ^ 2 := by
  have hp0 : ∀ p ∈ P, p ≠ 0 := fun p hp => by
    have : (0 : ℝ) < p := hQ.trans_le (hP p hp)
    exact_mod_cast this.ne'
  refine (incidence_le_score d a c hQ hY hm hS hT hP).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← spectral_identity m d S T P x y a c hc]
  refine norm_sum_le_of_le _ fun χ _ => norm_sum_le_of_le _ fun z _ => ?_
  exact (norm_pair_product S T hp0 x y a c χ d (time z)).le

end Chowla.PrimeTwist.Spectrum

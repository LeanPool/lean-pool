/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.Mixing
public import LeanPool.OrdinaryChowla.PrimeTwist.RootLoss

/-!
# Edge-set versions of the expansion theorem

These statements allow an arbitrary subcollection of labelled edges,
including restrictions that depend on both endpoints. The label count
keeps multiplicities of distinct prime pairs on each edge.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ErdosGRH

variable {ι κ : Type*} {b : ℕ} [NeZero b]

/-- Each retained edge has its two prime labels and satisfies the location constraint. -/
def Located (S : Finset ι) (T : Finset κ) (E : ι → κ → Finset (ℕ × ℕ))
    (x : ι → ℝ) (y : κ → ℝ) (Q ε : ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ T, ∀ ⦃p q : ℕ⦄, (p, q) ∈ E i j →
    p ∈ dyadicPrimes Q ∧ q ∈ dyadicPrimes Q ∧
      |(p : ℝ) * x i - q * y j| ≤ ε * Q

/-- Both primes are units modulo \(b\) and the power congruence holds. -/
def Compatible (S : Finset ι) (T : Finset κ) (E : ι → κ → Finset (ℕ × ℕ))
    (a : ι → ZMod b) (c : κ → ZMod b) (d : ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ T, ∀ ⦃p q : ℕ⦄, (p, q) ∈ E i j → Matches d (a i) (c j) p q

omit [NeZero b] in
theorem label_count_le {S : Finset ι} {T : Finset κ} {E : ι → κ → Finset (ℕ × ℕ)}
    {x : ι → ℝ} {y : κ → ℝ} {a : ι → ZMod b} {c : κ → ZMod b}
    {d : ℕ} {Q ε : ℝ} (hE : Located S T E x y Q ε) (hcon : Compatible S T E a c d) :
    (∑ i ∈ S, ∑ j ∈ T, (E i j).card) ≤ (incidences S T (dyadicPrimes Q) x y a c d Q ε).card := by
  classical
  let P := dyadicPrimes Q
  let A := fun i j => (P ×ˢ P).filter (fun e =>
    Matches d (a i) (c j) e.1 e.2 ∧ |(e.1 : ℝ) * x i - e.2 * y j| ≤ ε * Q)
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ T, (A i j).card := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => card_le_card ?_
      rintro ⟨p, q⟩ hpq
      obtain ⟨hp, hq, hloc⟩ := hE i hi j hj hpq
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hp, hq⟩, hcon i hi j hj hpq, hloc⟩
    _ = _ := by
      simp only [incidences, A, P, card_eq_sum_ones, sum_filter, sum_product]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]

theorem eventually_labelled_mixing (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q ε M : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → Y⁻¹ ≤ ε → ε ≤ 1 →
      ∀ (b : ℕ) [NeZero b], (b : ℝ) ≤ Y ^ C → ∀ (d : ℕ)
        {ι κ : Type*} (S : Finset ι) (T : Finset κ) (x : ι → ℝ) (y : κ → ℝ) (a : ι → ZMod b)
        (c : κ → ZMod b) (E : ι → κ → Finset (ℕ × ℕ)),
      Configuration S x Y M → Configuration T y Y M → (∀ j ∈ T, IsUnit (c j)) →
      Located S T E x y Q ε → Compatible S T E a c d →
      ((∑ i ∈ S, ∑ j ∈ T, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      discrepancyConst * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      arithmeticConst * ((rootCount b d : ℝ) / b.totient) * (ε * S.card * T.card / Y) := by
  filter_upwards [eventually_mixing hGRH C hC] with Y h
  intro Q ε M hQ₁ hQ₂ hε₁ hε₂ b _ hb d ι κ S T x y a c E hS hT hc hE hcon
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (label_count_le hE hcon))
    (by positivity)).trans (h Q ε M hQ₁ hQ₂ hε₁ hε₂ b hb d S T x y a c hS hT hc)

theorem eventually_self_mixing (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q ε M : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → Y⁻¹ ≤ ε → ε ≤ 1 →
      ∀ (b : ℕ) [NeZero b], (b : ℝ) ≤ Y ^ C → ∀ (d : ℕ), 0 < d →
      ∀ {ι : Type*} (S : Finset ι) (x : ι → ℝ) (a : ι → ZMod b) (E : ι → ι → Finset (ℕ × ℕ)),
      Configuration S x Y M → (∀ i ∈ S, IsUnit (a i)) →
      Located S S E x x Q ε → Compatible S S E a a d →
      ((∑ i ∈ S, ∑ j ∈ S, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      discrepancyConst * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) * S.card +
      arithmeticConst * (rootLoss d / Real.sqrt b) * (ε * S.card * S.card / Y) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_labelled_mixing hGRH C hC] with Y hY h
  intro Q ε M hQ₁ hQ₂ hε₁ hε₂ b _ hb d hd ι S x a E hS ha hE hcon
  have hY₀ : 0 < Y := by linarith
  have hε : 0 < ε := (inv_pos.mpr hY₀).trans_le hε₁
  have H := h Q ε M hQ₁ hQ₂ hε₁ hε₂ b hb d S S x x a a E hS hS ha hE hcon
  rw [← sq (S.card : ℝ), Real.sqrt_sq (Nat.cast_nonneg _)] at H
  exact H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rootCount_ratio hd b) arithmeticConst_pos.le) (by positivity)))

theorem eventually_location_mixing (hGRH : GRH.DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q ε M : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → Y⁻¹ ≤ ε → ε ≤ 1 →
      ∀ {ι κ : Type*} (S : Finset ι) (T : Finset κ) (x : ι → ℝ) (y : κ → ℝ)
        (E : ι → κ → Finset (ℕ × ℕ)),
      Configuration S x Y M → Configuration T y Y M → Located S T E x y Q ε →
      ((∑ i ∈ S, ∑ j ∈ T, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      discrepancyConst * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt ((S.card : ℝ) * T.card) +
      arithmeticConst * (ε * S.card * T.card / Y) := by
  filter_upwards [eventually_labelled_mixing hGRH 0 le_rfl] with Y h
  intro Q ε M hQ₁ hQ₂ hε₁ hε₂ ι κ S T x y E hS hT hE
  have hcon : Compatible S T E (fun _ => (1 : ZMod 1)) (fun _ => 1) 1 := by
    intro i hi j hj p q _
    exact ⟨by rw [Subsingleton.elim (p : ZMod 1) 1]; exact isUnit_one,
      by rw [Subsingleton.elim (q : ZMod 1) 1]; exact isUnit_one, Subsingleton.elim _ _⟩
  have H := h Q ε M hQ₁ hQ₂ hε₁ hε₂ 1 (by simp) 1 S T x y (fun _ => 1)
    (fun _ => 1) E hS hT (fun _ _ => isUnit_one) hE hcon
  simpa only [rootCount_one, Nat.totient_one, Nat.cast_one, div_one, mul_one] using H

theorem eventually_location_self (hGRH : GRH.DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q ε M : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y → Y⁻¹ ≤ ε → ε ≤ 1 →
      ∀ {ι : Type*} (S : Finset ι) (x : ι → ℝ) (E : ι → ι → Finset (ℕ × ℕ)),
      Configuration S x Y M → Located S S E x x Q ε →
      ((∑ i ∈ S, ∑ j ∈ S, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2 ≤
      discrepancyConst * M * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) * S.card +
      arithmeticConst * (ε * S.card * S.card / Y) := by
  filter_upwards [eventually_location_mixing hGRH] with Y h
  intro Q ε M hQ₁ hQ₂ hε₁ hε₂ ι S x E hS hE
  have H := h Q ε M hQ₁ hQ₂ hε₁ hε₂ S S x x E hS hS hE
  rwa [← sq (S.card : ℝ), Real.sqrt_sq (Nat.cast_nonneg _)] at H

end Chowla.PrimeTwist.Spectrum

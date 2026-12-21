/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Raw
public import LeanPool.OrdinaryChowla.Lift.Kernel
public import LeanPool.OrdinaryChowla.PrimeTwist.PrimeCount

/-! # A common horizontal obstruction on a positive proportion of vertices -/

@[expose] public section
open Filter Finset Chowla.Lift Chowla.Lift.Poly
namespace Chowla.PrimeTwist.Spectrum

/-- The same multiplier and the same nonzero integral horizontal form work
at every selected vertex. The approximating integral polynomial may depend
on the vertex. Both the height and the reciprocal proportion have polynomial
bounds in the original parameter. -/
def Frequent.{u, v} (r d : ℕ) : Prop :=
  ∃ (C : ℕ) (c : ℝ), 0 < C ∧ 0 < c ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      ∀ {α : Type u} {ι : Type v} [Fintype ι] [Fintype α] [DecidableEq α] [Nonempty α]
        {B : Bracket ι} {b₀ : ℕ} {E : Edges α} {x : α → ℝ}
        {v : α → ℕ → ι → ℝ} {z : α → ℕ → ℝ} {h T : ℝ},
        Fintype.card ι = r → Positions E x (dyadicPrimes Q) Y Q → Balanced E →
        2 ≤ T → T ≤ ((dyadicPrimes Q).card : ℝ) ^ c → Q ^ 20 ≤ h → h ≤ Y →
        Y * ((dyadicPrimes Q).card : ℝ) ^ 2 ≤ T * countEdges E univ univ →
        0 < b₀ → (b₀ : ℝ) ≤ T → B.Bounded T → Raw B d b₀ E x v z Q h T →
        ∃ (S : Finset α) (a : ℕ) (m : ι → ℤ), Y ≤ T ^ C * S.card ∧
          0 < a ∧ (a : ℝ) ≤ T ^ C ∧ b₀ ∣ a ∧ m ≠ 0 ∧ (∀ t, |(m t : ℝ)| ≤ T ^ C) ∧
          ∀ i ∈ S, ∃ D : ℕ → ℤ, ∀ s : ℝ, |s - h * x i| ≤ h →
            |(a : ℝ) * (∑ t, (m t : ℝ) * vectorEval d (v i) s t) - rightEval d D s| ≤ T ^ C

end Chowla.PrimeTwist.Spectrum

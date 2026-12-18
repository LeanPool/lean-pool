/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Bipartition.Normal
public import LeanPool.OrdinaryChowla.Lift.Kernel
public import LeanPool.OrdinaryChowla.PrimeTwist.RawGraph

/-! # Uniform dilation on the surviving prescribed edges -/

@[expose] public section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Filter Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum

variable {ι α : Type*} [Fintype ι]

/-- Output after applying the scalar theorem successively to every coordinate.
The entire graph and all coordinate changes are fixed before subsequent deletions. -/
def Normalized (B : Bracket ι) (d A b₀ : ℕ) (E : Edges α) (x : α → ℝ)
    (v : α → ℕ → ι → ℝ) (z : α → ℕ → ℝ) (Y Q h K : ℝ) : Prop :=
  ∃ (S : Finset α) (b : ℕ) (R : α → ℕ → ι → ℤ) (W : ι → ℝ),
    0 < b ∧ (b : ℝ) ≤ K ∧ b₀ ∣ b ∧
    Y * ((dyadicPrimes Q).card : ℝ) ^ 2 ≤ K * countEdges E S S ∧
    (∀ i, |W i| ≤ Y ^ (d + 3)) ∧
    (∀ i ∈ S, HorizontalControl W (2 * d) A K h Y (x i) (normalVector d b (v i) (R i))) ∧
    ∀ ⦃i j p q⦄, i ∈ S → j ∈ S → (p, q) ∈ E i j →
      ∃ (c : ι → ℤ) (D : ℕ → ℤ), Nonempty (PolynomialEdge B (2 * d)
        (normalVector d b (v i) (R i)) (normalVector d b (v j) (R j))
        (normalCenter B d b (v i) (z i) (R i)) (normalCenter B d b (v j) (z j) (R j))
        p q c D K (h * x i / q) (h / Q))

/-- The power loss depends only on the degree, dimension and requested chart radius. -/
def Normalization.{u, v} (r d A : ℕ) : Prop :=
  ∃ (C : ℕ) (c : ℝ), 0 < C ∧ 0 < c ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      ∀ {α : Type u} {ι : Type v} [Fintype ι] [Fintype α] [DecidableEq α] [Nonempty α]
        {B : Bracket ι} {b₀ : ℕ} {E : Edges α} {x : α → ℝ}
        {v : α → ℕ → ι → ℝ} {z : α → ℕ → ℝ} {h T : ℝ},
        Fintype.card ι = r → Positions E x (dyadicPrimes Q) Y Q → Balanced E →
        2 ≤ T → T ≤ ((dyadicPrimes Q).card : ℝ) ^ c → Q ^ 20 ≤ h →
        Y * ((dyadicPrimes Q).card : ℝ) ^ 2 ≤ T * countEdges E univ univ →
        0 < b₀ → (b₀ : ℝ) ≤ T → Raw B d b₀ E x v z Q h T →
        Normalized B d A b₀ E x v z Y Q h (T ^ C)

end Poly
end
end Chowla.Lift

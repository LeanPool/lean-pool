/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.DiscreteGreen
public import LeanPool.LPPCommonDirection.Busemann.Geometry.CocycleSoutheastOrder
import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.PotentialAlgebra
import Mathlib.Tactic

/-!
# Cocycle spans and their limits

Cocycle spans add along ordered chains and bound sums of Jacobian determinants over boxes.
Coordinate ergodic limits identify the normalized span with the distance between tilts. This
supports the proof of Proposition 6.3 of *Geodesics with a common direction in the planar corner
growth model*.
-/

@[expose] public section

open MeasureTheory Filter LPPDifferentiability LPP.Busemann
open scoped BigOperators Topology

namespace LPP.NoThreeGeodesics

/-- Equation `eq:circ-S`: the endpoint difference of the potential is the span. -/
theorem cocycleSpan_eq_phiPotential_sub
    (B C : LatticeField) (n : ℕ) :
    cocycleSpan B C n =
      phiPotential B C ((n : ℤ), 0) - phiPotential B C (0, (n : ℤ)) := by
  simp only [cocycleSpan, phiPotential, cocyclePotential]
  ring

/-- Equation `eq:Sn`: spans add when the middle cocycle is inserted. -/
theorem cocycleSpan_add
    (B₁ B₂ B₃ : LatticeField) (n : ℕ) :
    cocycleSpan B₁ B₃ n = cocycleSpan B₁ B₂ n + cocycleSpan B₂ B₃ n := by
  simp only [cocycleSpan]
  ring

/-- A southeast ordered pair of additive cocycles has nonnegative span, `eq:order-B`, `eq:Sn`. -/
theorem cocycleSpan_nonneg
    (B C : LatticeField) (hB : isAdditive B) (hC : isAdditive C)
    (horder : cocycleSoutheastLE B C) (n : ℕ) :
    0 ≤ cocycleSpan B C n := by
  -- Southeast order makes the potential difference nondecreasing on east and south steps.
  have hφ := phiPotential_is_down_right_nondecreasing B C hB hC horder
  have hEastStep : ∀ k : ℕ,
      phiPotential B C ((k : ℤ), (n : ℤ)) ≤
        phiPotential B C (((k + 1 : ℕ) : ℤ), (n : ℤ)) := by
    intro k
    have h := (hφ ((k : ℤ), (n : ℤ))).1
    simpa only [latticeEast, Prod.mk_add_mk, add_zero,
      Nat.cast_add, Nat.cast_one] using h
  have hSouthStep : ∀ k : ℕ,
      phiPotential B C ((n : ℤ), ((k + 1 : ℕ) : ℤ)) ≤
        phiPotential B C ((n : ℤ), (k : ℤ)) := by
    intro k
    have h := (hφ ((n : ℤ), ((k + 1 : ℕ) : ℤ))).2
    simpa only [latticeNorth, Prod.mk_sub_mk, sub_zero,
      Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using h
  have hEast := monotone_nat_of_le_succ hEastStep (Nat.zero_le n)
  have hSouthAll : ∀ k : ℕ,
      phiPotential B C ((n : ℤ), (k : ℤ)) ≤ phiPotential B C ((n : ℤ), 0) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hSouthStep k).trans ih
  have hSouth := hSouthAll n
  rw [cocycleSpan_eq_phiPotential_sub]
  exact sub_nonneg.mpr (hEast.trans hSouth)

/-- Lemma 5.1 and `eq:circ-S`: the sum of Jacobian determinants over the box is bounded by the
product of the two endpoint cocycle spans. -/
theorem jacobianBoxSum_le_cocycleSpan_mul
    (ω : WeightEnvironment) (B₁ B₂ B₃ : LatticeField)
    (hadd₁ : isAdditive B₁) (hadd₂ : isAdditive B₂) (hadd₃ : isAdditive B₃)
    (hrec₁ : recoversEnvironment ω B₁)
    (hrec₂ : recoversEnvironment ω B₂)
    (hrec₃ : recoversEnvironment ω B₃)
    (horder₁₂ : cocycleSoutheastLE B₁ B₂)
    (horder₂₃ : cocycleSoutheastLE B₂ B₃) (n : ℕ) (hn : 0 < n) :
    jacobianBoxSum B₁ B₂ B₃ n ≤ cocycleSpan B₁ B₂ n * cocycleSpan B₂ B₃ n := by
  -- Rewrite the Green rectangle's endpoint differences as the two cocycle spans.
  have hGreen := (Proof.discrete_green ω B₁ B₂ B₃ hadd₁ hadd₂ hadd₃
    hrec₁ hrec₂ hrec₃ horder₁₂ horder₂₃ n hn).2
  change jacobianBoxSum B₁ B₂ B₃ n ≤
    (phiPotential B₁ B₂ ((n : ℤ), 0) - phiPotential B₁ B₂ (0, (n : ℤ))) *
      (phiPotential B₂ B₃ ((n : ℤ), 0) - phiPotential B₂ B₃ (0, (n : ℤ))) at hGreen
  rw [← cocycleSpan_eq_phiPotential_sub B₁ B₂ n,
    ← cocycleSpan_eq_phiPotential_sub B₂ B₃ n] at hGreen
  exact hGreen

/-- Equation `eq:S-lim`: on sign equality and convergence of the coordinate ergodic averages,
the limit of S_n/n is the ℓ¹ distance between the two tilts. -/
theorem Proof.cocycle_span_limit
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : DifferentiableShape}
    (P : DirectionIndexedBusemannProcess μ g) (D : Set Direction)
    (ω : WeightEnvironment)
    (hωsign : ω ∈ signEqualityEvent P D)
    (hωerg : ω ∈ birkhoffEvent P D)
    (ζ₁ ζ₂ : Direction) (hζ₁ : ζ₁ ∈ D) (hζ₂ : ζ₂ ∈ D)
    (horder : TiltStrictlyBefore (directionTilt g ζ₁) (directionTilt g ζ₂)) :
    Tendsto
      (fun n : ℕ =>
        cocycleSpan (B⁺[P, ζ₁] ω) (B⁺[P, ζ₂] ω) n / (n : ℝ))
      atTop
      (𝓝 (tiltDistance (directionTilt g ζ₁) (directionTilt g ζ₂))) := by
  have hshift : shiftEnvironment (0, 0) ω = ω := by
    funext z
    change ω ((0, 0) + z) = ω z
    exact congrArg ω (zero_add z)
  have hωinEvent : ω ∈ P.event := hωsign.1
  have hωerg' : ω ∈ birkhoffEvent P D := ⟨hωinEvent, hωerg.2⟩
  have h1eRaw := hωerg'.2 (0, 0) ζ₁ hζ₁ (1, 0) (Or.inl rfl)
  have h2eRaw := hωerg'.2 (0, 0) ζ₂ hζ₂ (1, 0) (Or.inl rfl)
  have h1nRaw := hωerg'.2 (0, 0) ζ₁ hζ₁ (0, 1) (Or.inr rfl)
  have h2nRaw := hωerg'.2 (0, 0) ζ₂ hζ₂ (0, 1) (Or.inr rfl)
  -- Take the four coordinate ergodic limits along the coordinate axes.
  have h1e : Tendsto
      (fun n : ℕ => B⁺[P, ζ₁] ω (0, 0) ((n : ℤ), 0) / (n : ℝ))
      atTop (𝓝 (shapeGradient g ζ₁ (1, 0))) := by
    simpa [hshift] using h1eRaw
  have h2e : Tendsto
      (fun n : ℕ => B⁺[P, ζ₂] ω (0, 0) ((n : ℤ), 0) / (n : ℝ))
      atTop (𝓝 (shapeGradient g ζ₂ (1, 0))) := by
    simpa [hshift] using h2eRaw
  have h1n : Tendsto
      (fun n : ℕ => B⁺[P, ζ₁] ω (0, 0) (0, (n : ℤ)) / (n : ℝ))
      atTop (𝓝 (shapeGradient g ζ₁ (0, 1))) := by
    simpa [hshift] using h1nRaw
  have h2n : Tendsto
      (fun n : ℕ => B⁺[P, ζ₂] ω (0, 0) (0, (n : ℤ)) / (n : ℝ))
      atTop (𝓝 (shapeGradient g ζ₂ (0, 1))) := by
    simpa [hshift] using h2nRaw
  -- Subtract the coordinate limits with the signs in `eq:Sn`.
  have hEast := h1e.sub h2e
  have hNorth := h2n.sub h1n
  have hsum := hEast.add hNorth
  have hseq :
      (fun n : ℕ => cocycleSpan (B⁺[P, ζ₁] ω) (B⁺[P, ζ₂] ω) n / (n : ℝ)) =
        (fun n : ℕ =>
          (B⁺[P, ζ₁] ω (0, 0) ((n : ℤ), 0) / (n : ℝ) -
            B⁺[P, ζ₂] ω (0, 0) ((n : ℤ), 0) / (n : ℝ)) +
          (B⁺[P, ζ₂] ω (0, 0) (0, (n : ℤ)) / (n : ℝ) -
            B⁺[P, ζ₁] ω (0, 0) (0, (n : ℤ)) / (n : ℝ))) := by
    funext n
    simp only [cocycleSpan]
    ring
  rw [hseq]
  -- Tilt order turns the signed gradient difference into the ℓ¹ distance.
  have h₁ : directionTilt g ζ₁ =
      (-(shapeGradient g ζ₁ (1, 0)), -(shapeGradient g ζ₁ (0, 1))) := rfl
  have h₂ : directionTilt g ζ₂ =
      (-(shapeGradient g ζ₂ (1, 0)), -(shapeGradient g ζ₂ (0, 1))) := rfl
  have htarget :
      (shapeGradient g ζ₁ (1, 0) - shapeGradient g ζ₂ (1, 0)) +
        (shapeGradient g ζ₂ (0, 1) - shapeGradient g ζ₁ (0, 1)) =
      tiltDistance (directionTilt g ζ₁) (directionTilt g ζ₂) := by
    have hfirst : (directionTilt g ζ₁).1 ≤ (directionTilt g ζ₂).1 := horder.1
    have hsecond : (directionTilt g ζ₂).2 ≤ (directionTilt g ζ₁).2 := horder.2.1
    have heast : shapeGradient g ζ₁ (1, 0) - shapeGradient g ζ₂ (1, 0) =
        (directionTilt g ζ₂).1 - (directionTilt g ζ₁).1 := by
      rw [h₁, h₂]
      ring
    have hnorth : shapeGradient g ζ₂ (0, 1) - shapeGradient g ζ₁ (0, 1) =
        (directionTilt g ζ₁).2 - (directionTilt g ζ₂).2 := by
      rw [h₁, h₂]
      ring
    rw [heast, hnorth]
    unfold tiltDistance
    rw [abs_of_nonneg (sub_nonneg.mpr hfirst), abs_of_nonpos (sub_nonpos.mpr hsecond)]
    ring
  simpa only [htarget] using hsum

end LPP.NoThreeGeodesics

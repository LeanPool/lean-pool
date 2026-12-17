/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.GeometryFromLift

/-!
# From a balanced graph to a simultaneous integral form

The thresholds are uniform over all choices of the underlying finite
types, the polynomial coefficients and all geometric data.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Chowla ErdosGRH

universe u v

theorem eventually_geometry (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (r N b : ℕ) (hb : 1 ≤ b) :
    ∀ᶠ Y : ℝ in atTop,
    ∀ {α : Type u} {ι : Type v} [Fintype α] [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (F : CentralLift.Geometry ι α) (S : CentralLift.Separation F)
      (B : Bracket α) (W : α → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ)
      (d D K h : ℝ) (E : Edges ι),
      Fintype.card α = r → F.pos.d = N → F.pos.P = dyadicPrimes F.pos.Q →
      Real.log Y ^ 1000000 ≤ F.pos.Q → F.pos.Q ^ 3 ≤ Y →
      CentralLift.Fits S → 0 < d → d ≤ 1 → (1 + F.J₀) * d ≤ 1 →
      F.pos.N ^ (-densityGap) ≤ 8 * d →
      F.Respects E → Positions E F.pos.X F.pos.P Y F.pos.Q → Balanced E →
      8 * d * (Fintype.card ι : ℝ) * F.pos.N ^ 2 ≤ countEdges E univ univ →
      F.pos.Q ≤ h → h ≤ Y → 1 ≤ K → K ≤ Y ^ smallLoss r →
      B.Bounded D → D ≤ Y ^ b → (∀ t, |W t| ≤ Y ^ b) →
      OriginalEdges F B K h v z E →
      (∀ i, HorizontalControl W N (sampleDegree N b) K h Y (F.pos.X i) (v i)) →
      ∃ V : Finset ι, geometryConclusion r N b D K h d Y F.pos.X v V := by
  filter_upwards [CentralLift.eventually_terminal.{v, u} hGRH,
    eventually_geometry_from_lift.{u, v} hGRH r N b hb] with Y ht hg
  intro α ι _ _ _ _ F S B W v z d D K h E hr hN hP hQ₁ hQ₂ hS hd hd' hj hn
    hE hp hsym hm hh hh' hK hk hB hD hW he hv
  obtain ⟨G, V, M, τ, ht'⟩ := ht ι α F S E d hP hQ₁ hQ₂ hS hd hd' hj hn hE hp hsym hm
  exact ⟨V, hg F B W v z d D K h E G V M τ hr hN hP hQ₁ hQ₂ hd hd' hn
    hh hh' hK hk hB hD hW ht' he (fun i _ => hv i)⟩

end Chowla.PrimeTwist.Spectrum

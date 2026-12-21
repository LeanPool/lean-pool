/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.NormalizedGeometry

/-!
# Recovering the unnormalized form on a prescribed vertex set

The ambient graph may contain arbitrary other vertices. Only comparisons
and chart bounds on the specified subset enter the argument.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift Chowla ErdosGRH

variable {ι : Type*} {E : Edges ι} {P : Finset ℕ} {Y Q : ℝ} {X : ι → ℝ}

/-- Restriction of the edge data to the specified vertex subtype. -/
def supportedEdges (E : Edges ι) (S : Finset ι) : Edges (↥S) :=
  fun i j => E i j

theorem supported_mass (E : Edges ι) (S : Finset ι) :
    countEdges (supportedEdges E S) univ univ = countEdges E S S := by
  unfold countEdges supportedEdges
  rw [sum_coe_sort S (fun i => ∑ j : ↥S, (E i j).card)]
  congr 1
  exact sum_congr rfl fun i _ => sum_coe_sort S (fun j => (E i j).card)

theorem supported_positions (hp : Positions E X P Y Q) (S : Finset ι) :
    Positions (supportedEdges E S) (fun i => X i) P Y Q :=
  ⟨hp.hY, hp.hQ, fun i => hp.scale i, fun i j hij =>
    hp.sep i j (fun h => hij (Subtype.ext h)), hp.primes, hp.band,
    fun {_ _ _ _} he => hp.labels he, fun {_ _ _ _} he => hp.loc he⟩

theorem supported_balanced (hb : Balanced E) (S : Finset ι) :
    Balanced (supportedEdges E S) := fun {_ _ _ _} he => hb he

universe u v

theorem eventually_supported_geometry (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (r d b : ℕ) (hb : 1 ≤ b) :
    ∃ (C : ℕ) (c : ℝ), 1 ≤ C ∧ 0 < c ∧
    ∀ᶠ Y : ℝ in atTop,
    ∀ {α : Type u} {ι : Type v} [Fintype α]
      (B : Bracket α) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ)
      (a : ℕ) (R : ι → ℕ → α → ℤ) (W : α → ℝ) (Q h D K T : ℝ)
      (E : Edges ι) (S : Finset ι),
      Fintype.card α = r →
      Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y → Q ^ 20 ≤ h → h ≤ Y →
      2 ≤ T → T ≤ ((dyadicPrimes Q).card : ℝ) ^ c →
      1 ≤ K → K ≤ T → B.Bounded D → D ≤ T → (∀ t, |W t| ≤ Y ^ b) →
      Positions E X (dyadicPrimes Q) Y Q → Balanced E →
      Y * ((dyadicPrimes Q).card : ℝ) ^ 2 ≤ T * countEdges E S S →
      (∀ i ∈ S, HorizontalControl W (2 * d) (sampleDegree (2 * d) b) K h Y (X i)
        (Poly.normalVector d a (v i) (R i))) →
      (∀ ⦃i j p q⦄, i ∈ S → j ∈ S → (p, q) ∈ E i j → ∃ c A,
        Nonempty (PolynomialEdge B (2 * d) (Poly.normalVector d a (v i) (R i))
          (Poly.normalVector d a (v j) (R j)) (z i) (z j) p q c A K (h * X i / q) (h / Q))) →
      ∃ i ∈ S, ∃ m : α → ℤ, m ≠ 0 ∧ (∀ t, |(m t : ℝ)| ≤ T ^ C) ∧
        ∃ D : ℕ → ℤ, ∀ s : ℝ, |s - h * X i| ≤ h →
          |(a : ℝ) * (∑ t, (m t : ℝ) * vectorEval d (v i) s t) - rightEval d D s| ≤ T ^ C := by
  classical
  obtain ⟨C, c, hC, hc, h⟩ := eventually_normalized_geometry.{u, v} hGRH r (2 * d) b hb
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [h] with Y hg
  intro α ι _ B X v z a R W Q h D K T E S hr hQ₁ hQ₂ hh hh' ht hT hK hk hB hD hW
    hp hsym hm hv he
  rw [← supported_mass] at hm
  let v' := fun i : ↥S => Poly.normalVector d a (v i) (R i)
  obtain ⟨hf, hs⟩ := hg B (fun i : ↥S => X i) v' (fun i => z i) W Q h D K T
    (supportedEdges E S) hr hQ₁ hQ₂ hh hh' ht hT hK hk hB hD hW (supported_positions hp S)
    (supported_balanced hsym S) hm (fun i => hv _ i.property)
    (fun {i j _ _} h => he i.property j.property h)
  obtain ⟨i, m, hm⟩ := LocalForm.recover (v := fun i : ↥S => v i)
    (R := fun i => R i) (b := a) hf hs
  exact ⟨i, i.property, m, hm⟩

end Chowla.PrimeTwist.Spectrum

/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.HorizontalHeight
public import LeanPool.OrdinaryChowla.PrimeTwist.Terminal

/-!
# Assembling the final comparison scale

This step discharges all the analytic and coefficient assumptions of
the terminal geometry from the original polynomial identities, the
logarithmic horizontal approximation and the final divisibility level.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] [DecidableEq ι] {N M b : ℕ}
  {B : Bracket α} {W : α → ℝ} {V : Finset ι} {E : Edges ι} {X : ι → ℝ}
  {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ} {τ : ι → ℕ → ℤ}
  {D K h Y Q ρ : ℝ}

/-- Polynomial degree needed for sampling after the physical scale estimate. -/
def sampleDegree (N b : ℕ) := geometryHeight N (physicalPower N b)

/-- Size hypotheses depending only on fixed degree, dimension and
growth exponent. -/
structure GeometricScale (r N b : ℕ) (Y : ℝ) : Prop where
  horizontal : horizontalCost N ≤ Y
  physical : physicalConst r N ≤ Y
  log : 16 * (exponent (physicalPower N b) : ℝ) ≤ Real.log Y
  dimension : (r : ℝ) ≤ Y
  samples : ((sampleDegree N b + 2 : ℕ) : ℝ) ≤ Y
  degree : (N : ℝ) * ((sampleDegree N b + 3 : ℕ) : ℝ) ≤ Y

theorem eventually_geometricScale (r N b : ℕ) :
    ∀ᶠ Y : ℝ in atTop, GeometricScale r N b Y := by
  filter_upwards [eventually_ge_atTop (horizontalCost N),
    eventually_ge_atTop (physicalConst r N),
    Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (16 * (exponent (physicalPower N b) : ℝ))),
    eventually_ge_atTop (r : ℝ), eventually_ge_atTop ((sampleDegree N b + 2 : ℕ) : ℝ),
    eventually_ge_atTop ((N : ℝ) * ((sampleDegree N b + 3 : ℕ) : ℝ))]
    with Y hh hp hl hr hs hd
  exact ⟨hh, hp, hl, hr, hs, hd⟩

theorem RawGraph.toTerminal
    (g : RawGraph B W N (sampleDegree N b) M K h Y Q X v z τ E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q)
    (hs : Scale Y Q (dyadicPrimes Q).card)
    (hg : GeometricScale (Fintype.card α) N b Y)
    (hl : ∀ i ∈ V, capacity (length Y (dyadicPrimes Q).card) (dyadicPrimes Q).card ≤
      (row E V i).card)
    (hm : Q ^ rounds Y ≤ (M : ℝ)) (hh : Q ≤ h) (hh' : h ≤ Y)
    (hK : 1 ≤ K) (hk : K ≤ Y ^ b) (hB : B.Bounded D) (hD : D ≤ Y ^ b)
    (hW : ∀ t, |W t| ≤ Y ^ b)
    (hρ : 0 < ρ) (he : ρ * Y ≤ edgeMass Q E V)
    (h₁ : primeThreshold (sampleDegree N b) Q ≤ ρ)
    (h₂ : testHeight (Fintype.card α) (sampleDegree N b)
      (enlargedError N (sampleDegree N b) K) ρ ≤ Y) :
    Terminal B W N (physicalPower N b) M (length Y (dyadicPrimes Q).card)
      D (enlargedError N (sampleDegree N b) K) ((2 * Q) ^ N)
      (physicalError (Fintype.card α) N D K (Y ^ b) Y) h Y Q ρ X v z τ E V := by
  have hY : 12 ≤ Y := by linarith [hs.y16]
  have hY₀ := hs.ypos
  have hQ := hs.qpos
  have hK₀ := zero_le_one.trans hK
  have hA : 1 ≤ sampleDegree N b := by unfold sampleDegree geometryHeight; omega
  have hH := physicalError_height hp.hY hg.physical hB.nonneg hD hK₀ hk
  have hH₀ := physicalError_nonneg (Fintype.card α) N hB.nonneg hK₀ (Y ^ b) Y
  have hYb := pow_le_pow_right₀ hp.hY (physicalPower_base N b)
  refine ⟨hp, ?_, g.lifted hp hh hh' hY hK₀ (by positivity) hA hg.samples hB hW,
    ?_, fun t => (hW t).trans hYb, hB, hD.trans hYb, ⟨hQ.trans_le hh, hh'⟩,
    scale_length_le hs (physicalPower_two _ _),
    (hs.power_bound N).trans (pow_le_pow_right₀ hp.hY (physicalPower_exp _ _)),
    hH, hK.trans (enlargedError_ge _ _ hK₀), hρ, he, h₁, h₂, hg.dimension, hg.degree⟩
  · refine ⟨hp.labelling, hl, hs.walk_size _ (hp.card_bound V),
      one_le_pow₀ (by linarith [hp.hQ]), ?_, hH₀, ?_⟩
    · exact fun p hp' => pow_le_pow_left₀ (Nat.cast_nonneg _) (hp.band p hp').2 _
    · exact scale_precision hs (physicalPower_exp _ _) (physicalPower_two _ _) hg.log hm hH₀ hH
  · intro i hi j hj _ t
    exact HorizontalControl.coeff (g.horizontal i hi) hY hg.horizontal (hp.scale i).1 (hp.scale i).2
      (hp.hQ.trans hh) hh' hk hA hW (Nat.le_of_lt_succ (mem_range.mp hj)) t

end Chowla.PrimeTwist.Spectrum

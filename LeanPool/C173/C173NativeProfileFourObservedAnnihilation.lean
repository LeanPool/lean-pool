/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileFourObservedWitness
public import LeanPool.C173.C173NativeProfileFourProbeAnnihilation
import LeanPool.C173.C173NativeProfileFourObservedBlock

/-! # Four measured probes kill fewer than four native occupied time slots -/
@[expose] public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
namespace C173.Call47

open Pathwise RootDensity Hierarchy C173.SpringBridge

/-- The actual four-date-probe product annihilates every monomial of
the original harmonic path occupying strictly fewer than four time
slots. Each occupied slot may be repeated in the monomial arbitrarily.
No artificial path, density choice or bound on degree is needed. -/
theorem nativeProfile_four_bridge_observed_annihilates_slots {ι Ω D : Type}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [Fintype D]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (R : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T) (hRi : R.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H) (a b c : Fin 4 → Horizon (H : ℝ))
    (hab : ∀ i, (a i : ℝ) ≤ b i) (hbc : ∀ i, (b i : ℝ) ≤ c i)
    (hsep : ∀ i j, i < j → (c i : ℝ) ≤ a j)
    (d : D → Horizon (H : ℝ)) (w : List D) (hD : Fintype.card D < 4) :
    let ν := homogeneousObservedLaw (H := H) R
    let W := nativeProfileFourBridgeProbe α a b c
    (∫ y, W y * C173.Call29.occurrenceProduct (fun i ↦ y (d i)) w ∂ν) = 0 := by
  classical
  let z (ω : Ω) := Call34.observe (R.stateSegment H ω)
  let X := nativeProfileFourBridgeBlock α a b c d z
  let V := Matrix.of (fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P])
  let p (i : Fin 4) : FourBridgeBlockIndex D := Sum.inl i
  let s (i : D) : FourBridgeBlockIndex D := Sum.inr (Sum.inr i)
  obtain ⟨hPSD, hLaw, hX, hP⟩ :=
    nativeProfile_four_bridge_observed_block G h16 hα hκ hT R hRi hH a b c hab hbc hsep d
  change (∀ i j, V (p i) (s j) = brightBridgeCovariance α T (a i) (b i) (c i) (d j)) at hX
  have hS (i j : Fin 4) (k : D) (hij : i ≠ j) : V (p i) (s k) * V (p j) (s k) = 0 := by
    rw [hX, hX]
    rcases lt_or_gt_of_ne hij with h | h
    · exact bright_bridge_covariance_disjoint α T (hab _) (hbc _) (hsep i j h) (hab _) (hbc _) _
    · rw [mul_comm]
      exact bright_bridge_covariance_disjoint α T (hab _) (hbc _) (hsep j i h) (hab _) (hbc _) _
  have hZero := nativeProfile_four_probe_annihilates_slots hPSD hLaw p s w hD hP hS
  exact (nativeProfile_four_bridge_observed_occurrence_integral (α := α) R hH
    a b c d w).trans hZero

end C173.Call47

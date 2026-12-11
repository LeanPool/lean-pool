/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringRemainderClock

/-! # C173 Native Spring One Slot Clock -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity

/-- The exact original bright witness kills all remaining weighted
one-slot terms, on any finite clock with a bounded measurable multiplier.
In particular one factor of the original double clock can contribute
a coefficient, but no observed coordinate. -/
theorem actual_original_spring_one_slot_clock_zero
    {Ω ι S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a b c p q r : Horizon (H : ℝ))
    (hab : (a : ℝ) ≤ b) (hbc : (b : ℝ) ≤ c) (hsep : (c : ℝ) ≤ p)
    (hpq : (p : ℝ) ≤ q) (hqr : (q : ℝ) ≤ r)
    {ν : Measure S} [IsFiniteMeasure ν] (t : S → Horizon (H : ℝ))
    (ht : Measurable t) (n : ℕ)
    (K : S → ℝ) (hK : Measurable K) (M : ℝ) (hM : ∀ᵐ s ∂ν, ‖K s‖ ≤ M) :
    let Y (t : Horizon (H : ℝ)) (w : Ω) := Call34.observe (path.stateSegment H w) t
    let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y a b c
    let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y p q r
    let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
    let F (w : Ω) := W w*∫ s, Y (t s) w ^ n * K s ∂ν
    Integrable F P ∧ (∫ w, F w ∂P) = 0 := by
  let z : Horizon (H : ℝ) := ⟨0, le_rfl, H.coe_nonneg⟩
  have hZ : ∀ᵐ _ : S ∂ν, (0 = 1 ∧ n=1) ∨
      (brightBridgeCovariance α T a b c (z : ℝ) = 0 ∧
        brightBridgeCovariance α T p q r (z : ℝ) = 0) :=
    Filter.Eventually.of_forall fun _ => Or.inr
      ⟨bright_bridge_covariance_before α T hab hbc a.property.1,
        bright_bridge_covariance_before α T hpq hqr p.property.1⟩
  simpa only [pow_zero, one_mul] using
    actual_original_spring_remainder_clock_zero G h16 hα hκ hT path hind hH
      a b c p q r hab hbc hsep hpq hqr (ν := ν) (fun _ => z) t
      measurable_const ht 0 n K hK M hM hZ

end C173.SpringBridge

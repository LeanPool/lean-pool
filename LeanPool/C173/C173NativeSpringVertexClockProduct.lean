/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringNativeEndpointClock
import Mathlib.MeasureTheory.Integral.Prod

/-! # C173 Native Spring Vertex Clock Product -/
public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call40 C173.Call44

/-- Square/cross products of the exact original readout clocks have
absolute integrable pairing with the original two-bridge witness. -/
theorem actual_original_spring_vertex_clock_product_integrable
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a b c p q r : Horizon (H : ℝ))
    (k l : VertexKind) (m n : ℕ) :
    let Y (t : Horizon (H : ℝ)) (w : Ω) := Call34.observe (path.stateSegment H w) t
    let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y a b c
    let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y p q r
    let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
    Integrable (fun w => W w * ((∫ t, Y t w ^ m ∂vertexTimeMeasure H k)*
      (∫ t, Y t w ^ n ∂vertexTimeMeasure H l))) P := by
  let ν₁ := vertexTimeMeasure H k
  let ν₂ := vertexTimeMeasure H l
  let _ : IsFiniteMeasure ν₁ := vertex_time_finite H k
  let _ : IsFiniteMeasure ν₂ := vertex_time_finite H l
  let ν := ν₁.prod ν₂
  let Y (t : Horizon (H : ℝ)) (w : Ω) := Call34.observe (path.stateSegment H w) t
  let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y a b c
  let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y p q r
  let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
  let F (s : Ω × (Horizon (H : ℝ) × Horizon (H : ℝ))) :=
    W s.1 * (Y s.2.1 s.1 ^ m * Y s.2.2 s.1 ^ n)
  have hF : Integrable F (P.prod ν) :=
    actual_bright_bridge_joint_monomial_integrable G h16 hα hκ hT path hind hH
      a b c p q r (ν := ν) Prod.fst Prod.snd measurable_fst measurable_snd m n
  change Integrable (fun w => W w * ((∫ t, Y t w ^ m ∂ν₁) * (∫ t, Y t w ^ n ∂ν₂))) P
  refine hF.integral_prod_left.congr (Eventually.of_forall fun w => ?_)
  simp only [F, integral_const_mul]
  rw [integral_prod_mul (μ := ν₁) (ν := ν₂) (f := fun t => Y t w ^ m)
    (g := fun t => Y t w ^ n)]
end C173.SpringBridge

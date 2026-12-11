/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringRemainderClock
public import LeanPool.C173.C173Call44NativeFubiniCandidate
import Mathlib.MeasureTheory.Integral.Prod

/-! # C173 Native Spring Native Endpoint Clock -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call40 C173.Call44

/-- Exact removal on the literal original vertex clocks, including
both endpoint Diracs and the ordinary physical trace/force window
in the (1,1) case. The kernel can be a genuine continuous dark
covariance; no normalizing mass or disjointness of the clocks is
assumed. -/
theorem actual_original_spring_native_endpoint_or_linear_clock_zero
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a b c p q r : Horizon (H : ℝ))
    (hab : (a : ℝ) ≤ b) (hbc : (b : ℝ) ≤ c) (hsep : (c : ℝ) ≤ p)
    (hpq : (p : ℝ) ≤ q) (hqr : (q : ℝ) ≤ r)
    (k l : VertexKind) (m n : ℕ)
    (K : Horizon (H : ℝ) × Horizon (H : ℝ) → ℝ) (hK : Continuous K)
    (kill : (m = 1 ∧ n = 1) ∨ k = .endpointZero ∨ k = .endpointHorizon) :
    let ν := (vertexTimeMeasure H k).prod (vertexTimeMeasure H l)
    let Y (t : Horizon (H : ℝ)) (w : Ω) := Call34.observe (path.stateSegment H w) t
    let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y a b c
    let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y p q r
    let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
    let F (w : Ω) := W w*∫ s, Y s.1 w ^ m * Y s.2 w ^ n * K s ∂ν
    Integrable F P ∧ (∫ w, F w ∂P) = 0 := by
  let ν₁ := vertexTimeMeasure H k
  let ν₂ := vertexTimeMeasure H l
  let _ : IsFiniteMeasure ν₁ := vertex_time_finite H k
  let _ : IsFiniteMeasure ν₂ := vertex_time_finite H l
  let ν := ν₁.prod ν₂
  have hCmp : IsCompact (univ : Set (Horizon (H : ℝ) × Horizon (H : ℝ))) := isCompact_univ
  obtain ⟨M, hM⟩ := hCmp.exists_bound_of_continuousOn hK.continuousOn
  have h₁ : ∀ᵐ s ∂ν, ‖K s‖ ≤ M := Filter.Eventually.of_forall fun s => hM s trivial
  have hZ : ∀ᵐ s : Horizon (H : ℝ) × Horizon (H : ℝ) ∂ν, (m=1 ∧ n=1) ∨
      (brightBridgeCovariance α T a b c (s.1 : ℝ) = 0 ∧
        brightBridgeCovariance α T p q r (s.1 : ℝ) = 0) := by
    rcases kill with yes | rfl | rfl
    · exact Filter.Eventually.of_forall fun _ => Or.inl yes
    · let v : Horizon (H : ℝ) := ⟨0, le_rfl, H.coe_nonneg⟩
      have hd : ∀ᵐ t ∂ν₁, t = v := by
        change ∀ᵐ t ∂Measure.dirac v, t = v
        simp only [ae_dirac_eq, Filter.eventually_pure]
      filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := ν₂)).ae hd] with s hs
      have hs₀ : (s.1 : ℝ) = 0 := congrArg Subtype.val hs
      rw [hs₀]
      exact Or.inr ⟨bright_bridge_covariance_before α T hab hbc a.property.1,
        bright_bridge_covariance_before α T hpq hqr p.property.1⟩
    · let v : Horizon (H : ℝ) := ⟨H, H.coe_nonneg, le_rfl⟩
      have hd : ∀ᵐ t ∂ν₁, t = v := by
        change ∀ᵐ t ∂Measure.dirac v, t = v
        simp only [ae_dirac_eq, Filter.eventually_pure]
      filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := ν₂)).ae hd] with s hs
      have hsH : (s.1 : ℝ) = H := congrArg Subtype.val hs
      rw [hsH]
      exact Or.inr ⟨bright_bridge_covariance_after α T hab hbc c.property.2,
        bright_bridge_covariance_after α T hpq hqr r.property.2⟩
  exact actual_original_spring_remainder_clock_zero G h16 hα hκ hT path hind hH a b c p q r
    hab hbc hsep hpq hqr (ν := ν) Prod.fst Prod.snd measurable_fst measurable_snd
    m n K hK.measurable M h₁ hZ

end C173.SpringBridge

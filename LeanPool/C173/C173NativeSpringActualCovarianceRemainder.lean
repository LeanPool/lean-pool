/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringDarkTwoMonomialKernel
public import LeanPool.C173.C173StaticEq30ScalarKernel
public import LeanPool.C173.C173NativeSpringNativeEndpointClock
public import LeanPool.C173.C173NativeSpringOneSlotClock

/-! # C173 Native Spring Actual Covariance Remainder -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call38 C173.Call40 C173.Call43 C173.Call44

/-- One of the actual original conditional dark clock covariance
terms pairs to zero under the actual original measured two-bridge
experiment. Its compact coefficient is produced from the native
shifted dark law, which can be based at a nearby spring k while the
original bright witness is fixed at κ. Neither square is replaced. -/
theorem native_spring_actual_monomial_covariance_remainder_zero
    {Ω Ω' : Type*} {L R : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Finite L] [Finite R]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (G : PairGraph) {α κ k T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hk : 0 ≤ k) (hT : 0 < T)
    (hK : (pairStiffness G α k).PosDef)
    (path : GibbsQuarticPath P (harmonicGraphMatrix (C173.StaticEq30.pairSimpleGraph G) α κ) 0 0 T)
    (shifted : GibbsQuarticPath P' (pairStiffness G α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) (hShifted : shifted.InitialNoiseIndependent)
    {H : ℝ≥0} (hH : 0 < H)
    (a b c p q r : Horizon (H : ℝ))
    (hab : (a : ℝ) ≤ b) (hbc : (b : ℝ) ≤ c) (hsep : (c : ℝ) ≤ p)
    (hpq : (p : ℝ) ≤ q) (hqr : (q : ℝ) ≤ r)
    (f : L → Fin 2) (i : L → Site) (l : List L)
    (g : R → Fin 2) (j : R → Site) (u : List R)
    (d e : VertexKind) (m n : ℕ)
    (kill : m = 0 ∨ n = 0 ∨ (m = 1 ∧ n = 1) ∨ d = .endpointZero ∨ d = .endpointHorizon) :
    let μ := Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ shifted.stateSegment H))
      (0 : Call34.BrightPath H)
    let Y (t : Horizon (H : ℝ)) (w : Ω) := Call34.observe (path.stateSegment H w) t
    let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y a b c
    let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y p q r
    let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
    let F (w : Ω) (x : StatePath Site H) :=
      ∫ s, (Y s w) ^ m * nativeSpringDarkClockMonomial G α k f i l s x ∂vertexTimeMeasure H d
    let E (w : Ω) (x : StatePath Site H) :=
      ∫ t, (Y t w) ^ n * nativeSpringDarkClockMonomial G α k g j u t x ∂vertexTimeMeasure H e
    Integrable (fun w => W w * cov[F w, E w;μ]) P ∧
      (∫ w, W w * cov[F w, E w;μ] ∂P) = 0 := by
  classical
  let Γ := C173.StaticEq30.pairSimpleGraph G
  let μ := Call34.shiftedDarkKernel (P'.map (Call34.darkProject ∘ shifted.stateSegment H))
    (0 : Call34.BrightPath H)
  let Y (t : Horizon (H : ℝ)) (w : Ω) := Call34.observe (path.stateSegment H w) t
  let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y a b c
  let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) Y p q r
  let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
  let J := nativeSpringDarkClockMonomial (H := H) G α k f i l
  let K := nativeSpringDarkClockMonomial (H := H) G α k g j u
  let S := Horizon (H : ℝ) × Horizon (H : ℝ)
  let C (s : S) := cov[J s.1, K s.2;μ]
  let ν₁ := vertexTimeMeasure H d
  let ν₂ := vertexTimeMeasure H e
  let _ : IsFiniteMeasure ν₁ := vertex_time_finite H d
  let _ : IsFiniteMeasure ν₂ := vertex_time_finite H e
  let F (w : Ω) (x : StatePath Site H) := ∫ s, (Y s w) ^ m * J s x ∂ν₁
  let E (w : Ω) (x : StatePath Site H) := ∫ t, (Y t w) ^ n * K t x ∂ν₂
  have hC : Continuous C :=
    (native_spring_dark_two_monomial_kernel G hK hα hk hT shifted hShifted hH f i l g j u).1
  have ec (w : Ω) : cov[F w, E w;μ] =
      ∫ s : S, (Y s.1 w) ^ m * (Y s.2 w) ^ n * C s ∂(ν₁.prod ν₂) := by
    have hy : Continuous (fun t : Horizon (H : ℝ) => Y t w) :=
      (Call34.observe (path.stateSegment H w)).continuous
    exact (native_spring_dark_monomial_vertex_covariance G hK hα hk hT shifted
      hShifted hH f i l g j u d e (fun s => (Y s w) ^ m)
      (fun s => (Y s w) ^ n) (hy.pow m) (hy.pow n)).2.2
  have h16 : Fintype.card Site = 16 := by norm_num [Site]
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (univ : Set S)).exists_bound_of_continuousOn
    hC.continuousOn
  have hB : ∀ᵐ s ∂(ν₁.prod ν₂), ‖C s‖ ≤ M :=
    Eventually.of_forall fun s => hM s trivial
  change Integrable (fun w => W w * cov[F w, E w;μ]) P ∧
    (∫ w, W w * cov[F w, E w;μ] ∂P) = 0
  simp_rw [ec]
  rcases kill with hm|hn|hrem
  · subst m
    simpa only [pow_zero, one_mul] using
      actual_original_spring_one_slot_clock_zero Γ h16 hα hκ hT path hind hH
        a b c p q r hab hbc hsep hpq hqr (ν := ν₁.prod ν₂) Prod.snd measurable_snd
        n C hC.measurable M hB
  · subst n
    simpa only [pow_zero, mul_one] using
      actual_original_spring_one_slot_clock_zero Γ h16 hα hκ hT path hind hH
        a b c p q r hab hbc hsep hpq hqr (ν := ν₁.prod ν₂) Prod.fst measurable_fst
        m C hC.measurable M hB
  · exact actual_original_spring_native_endpoint_or_linear_clock_zero Γ h16 hα hκ hT
      path hind hH a b c p q r hab hbc hsep hpq hqr d e m n C hC hrem

end C173.SpringBridge

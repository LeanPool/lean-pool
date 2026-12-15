/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringDarkSameClockStationary
public import LeanPool.C173.C173NativeSpringTwoClockCovarianceCore
public import LeanPool.C173.C173Call44NativeFubiniCandidate
import Mathlib.MeasureTheory.Integral.Prod

/-! # C173 Native Spring Dark Monomial Vertex Covariance -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
namespace C173.SpringBridge

open C173.Pathwise C173.RootDensity C173.Call38 C173.Call40 C173.Call43 C173.Call44

/-- An actual original row-labelled product of native projected path
coordinates, all taken at the same physical vertex-clock date. -/
def nativeSpringDarkClockMonomial {H : ℝ≥0} {L : Type}
    (G : PairGraph) (α κ : ℝ) (a : L → Fin 2) (i : L → Site) (l : List L)
    (s : Horizon (H : ℝ)) (x : StatePath Site H) : ℝ :=
  Call29.occurrenceProduct (pairLabels G α κ a i (fun _ => s) x) l

theorem native_spring_dark_clock_monomial_continuous {H : ℝ≥0} {L : Type}
    (G : PairGraph) (α κ : ℝ) (a : L → Fin 2) (i : L → Site) (l : List L) :
    Continuous (fun p : StatePath Site H × Horizon (H : ℝ) =>
      nativeSpringDarkClockMonomial G α κ a i l p.2 p.1) := by
  have hE : Continuous (fun p : StatePath Site H × Horizon (H : ℝ) => p.1 p.2) :=
    continuous_fst.eval continuous_snd
  have hRow (j : L) : Continuous (fun p : StatePath Site H × Horizon (H : ℝ) =>
      pairLabels G α κ a i (fun _ => p.2) p.1 j) := by
    change Continuous (fun p : StatePath Site H × Horizon (H : ℝ) =>
      Call27.linearMode (pairLegRow G α κ (a j) (i j)) (p.1 p.2))
    refine (show Continuous (Call27.linearMode (pairLegRow G α κ (a j) (i j))) from
      continuous_finsetSum _ (fun v _ => continuous_const.mul (continuous_apply v))).comp hE
  induction l with
  | nil => exact continuous_const
  | cons j l ih => exact (hRow j).fun_mul ih

private theorem native_dark_clock_weight_uniform
    {Ω : Type*} {L : Type} [MeasurableSpace Ω] [Finite L]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α κ T : ℝ}
    (hK : (pairStiffness G α κ).PosDef) (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a : L → Fin 2) (i : L → Site) (l : List L)
    (β : Horizon (H : ℝ) → ℝ) (hβ : Continuous β) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
      (0 : Call34.BrightPath H)
    let F (x : StatePath Site H) (s : Horizon (H : ℝ)) :=
      β s * nativeSpringDarkClockMonomial G α κ a i l s x
    ∃ M : ℝ, ∀ s, MemLp (fun x => F x s) 2 μ ∧ (∫ x, (F x s) ^ 2 ∂μ) ≤ M := by
  classical
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
    (0 : Call34.BrightPath H)
  let J := nativeSpringDarkClockMonomial (H := H) G α κ a i l
  let z₀ : Horizon (H : ℝ) := ⟨0, le_rfl, H.coe_nonneg⟩
  let C := ∫ x, (J z₀ x) ^ 2 ∂μ
  have hC : 0 ≤ C := integral_nonneg (fun _ => sq_nonneg _)
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (univ : Set (Horizon (H :
    ℝ)))).exists_bound_of_continuousOn
    hβ.continuousOn
  change ∃ B : ℝ, ∀ s, MemLp (fun x => β s * J s x) 2 μ ∧
    (∫ x, (β s * J s x) ^ 2 ∂μ) ≤ B
  refine ⟨M ^ 2 * C, ?_⟩
  intro s
  have q := native_spring_dark_same_clock_monomial_second_stationary G hK hα hκ hT
    path hind hH a i l s z₀
  have q₁ : MemLp (J s) 2 μ := q.1
  have q₂ : (∫ x, (J s x) ^ 2 ∂μ) = C := q.2
  refine ⟨q₁.const_mul _, ?_⟩
  simp only [mul_pow, integral_const_mul, q₂]
  apply mul_le_mul_of_nonneg_right _ hC
  rw [← sq_abs (β s)]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hM s trivial) _

/-- Measured product-clock covariance of matrices/identity dark-leg
monomials on the actual harmonic graph. Both vertex terms are L² on
the original zero-observation dark marginal. No new covariance or
moment premise remains: the weights are actual fixed-y functions. -/
theorem native_spring_dark_monomial_vertex_covariance
    {Ω : Type*} {L R : Type} [MeasurableSpace Ω]
    [Finite L] [Finite R]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α κ T : ℝ}
    (hK : (pairStiffness G α κ).PosDef) (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a : L → Fin 2) (i : L → Site) (l : List L)
    (b : R → Fin 2) (j : R → Site) (r : List R)
    (k o : VertexKind) (β δ : Horizon (H : ℝ) → ℝ)
    (hβ : Continuous β) (hδ : Continuous δ) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
      (0 : Call34.BrightPath H)
    let ν := vertexTimeMeasure H k
    let ρ := vertexTimeMeasure H o
    let J := nativeSpringDarkClockMonomial (H := H) G α κ a i l
    let K := nativeSpringDarkClockMonomial (H := H) G α κ b j r
    let A (x : StatePath Site H) := ∫ s, β s * J s x ∂ν
    let B (x : StatePath Site H) := ∫ t, δ t * K t x ∂ρ
    MemLp A 2 μ ∧ MemLp B 2 μ ∧
      cov[A, B;μ] = ∫ p : Horizon (H : ℝ) × Horizon (H : ℝ),
        (β p.1 * δ p.2) * cov[J p.1, K p.2;μ] ∂(ν.prod ρ) := by
  classical
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
    (0 : Call34.BrightPath H)
  let _ : IsProbabilityMeasure μ :=
    (C173.native_harmonic_conditional_legs_gaussian _ hK hT path hind hH
      (0 : Call34.BrightPath H) (fun _ : Unit => pairLegRow G α κ 0 0)
      (fun _ => ⟨0, le_rfl, H.coe_nonneg⟩)).isProbabilityMeasure
  let ν := vertexTimeMeasure H k
  let ρ := vertexTimeMeasure H o
  let _ : IsFiniteMeasure ν := vertex_time_finite H k
  let _ : IsFiniteMeasure ρ := vertex_time_finite H o
  let J := nativeSpringDarkClockMonomial (H := H) G α κ a i l
  let K := nativeSpringDarkClockMonomial (H := H) G α κ b j r
  let F (x : StatePath Site H) (s : Horizon (H : ℝ)) := β s * J s x
  let E (x : StatePath Site H) (t : Horizon (H : ℝ)) := δ t * K t x
  have fC : Continuous (fun p : StatePath Site H × Horizon (H : ℝ) => F p.1 p.2) :=
    (hβ.comp continuous_snd).fun_mul (native_spring_dark_clock_monomial_continuous G α κ a i l)
  have eC : Continuous (fun p : StatePath Site H × Horizon (H : ℝ) => E p.1 p.2) :=
    (hδ.comp continuous_snd).fun_mul (native_spring_dark_clock_monomial_continuous G α κ b j r)
  obtain ⟨M, hM⟩ := native_dark_clock_weight_uniform G hK hα hκ hT path hind hH a i l β hβ
  obtain ⟨N, hN⟩ := native_dark_clock_weight_uniform G hK hα hκ hT path hind hH b j r δ hδ
  have h := native_spring_two_clock_covariance_fubini (μ := μ) (ν := ν) (ρ := ρ)
    F E fC.stronglyMeasurable eC.stronglyMeasurable M N hM hN
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  apply integral_congr_ae
  filter_upwards with p
  change cov[fun x => β p.1 * J p.1 x, fun x => δ p.2 * K p.2 x;μ] = _
  rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]

end C173.SpringBridge

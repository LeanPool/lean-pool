/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileE1ScoreSeat
import Mathlib.Tactic.Ring

/-! # Literal Appendix E1 for the native shifted observed root -/
@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
namespace C173.Call47
open Pathwise RootDensity Call38 Call40 Call44 StaticEq30

/-- Printed Eq. (E1) as a function of the original scalar observation.
Both endpoint insertions and both time integrals are unscaled readout
statistics on the actual clock. -/
def nativeProfileE1Score {H : ℝ≥0} (α k T : ℝ) (y : Call34.BrightPath H) : ℝ :=
  let v := nativeProfileDarkVariance α k T
  let N : ℝ := 16
  let y₀ := y ⟨0, le_rfl, H.coe_nonneg⟩
  let yH := y ⟨H, H.coe_nonneg, le_rfl⟩
  let s₂ := nativeProfileReadoutPower y 2
  let s₄ := nativeProfileReadoutPower y 4
  3 * v/(2 * α) + 3 * T/(4 * N * α ^ 2) -
    ((y₀ ^ 4 + yH ^ 4)/(8 * T * N ^ 3) + 3 * v * (y₀ ^ 2 + yH ^ 2)/(4 * T * N)) +
    (3/(2 * N ^ 2)-3 * α * v/(2 * T * N)) * s₂ - α * s₄/(2 * T * N ^ 3) + 3 * v * (H : ℝ)/2

private theorem physicalActionA_integrable_shifted {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α k T : ℝ} (hα : 0 < α) (hk : 0 ≤ k) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (y : Call34.BrightPath H) :
    Integrable (fun x ↦ physicalActionA (pairStiffness G α k) T H (extendPath H.coe_nonneg x))
      (Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y) := by
  let K := pairStiffness G α k
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
  have hK : K.PosDef := by
    dsimp only [K]
    rw [pairStiffness_eq_harmonicGraphMatrix]
    exact harmonicGraphMatrix_posDef (pairSimpleGraph G) hα hk
  have hV (k : VertexKind) : Integrable (fun x ↦ vertexContribution K T x k) μ :=
    (nativeProfile_vertexContribution_integral K hK hT path hind hH y k).1
  change Integrable (fun x ↦ physicalActionA K T H (extendPath H.coe_nonneg x)) μ
  let f (k : VertexKind) (x : StatePath Site H) := vertexContribution K T x k
  have hsum (x : StatePath Site H) : physicalActionA K T H (extendPath H.coe_nonneg x) =
      (f .endpointZero + (f .endpointHorizon + (f .force + f .trace))) x := by
    simpa only [linearKinds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Pi.add_apply, f] using physical_linear_action_vertices K hT x
  have he : (fun x ↦ physicalActionA K T H (extendPath H.coe_nonneg x)) =
      f .endpointZero + (f .endpointHorizon + (f .force + f .trace)) := funext hsum
  rw [he]
  exact (hV .endpointZero).add ((hV .endpointHorizon).add ((hV .force).add (hV .trace)))

private theorem cast_path_readback {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K K' : Site → Site → ℝ} {T : ℝ}
    (e : K = K') (p : GibbsQuarticPath P K 0 0 T) (hi : p.InitialNoiseIndependent)
    (H : ℝ≥0) :
    let q : GibbsQuarticPath P K' 0 0 T :=
      cast (congrArg (fun M ↦ GibbsQuarticPath P M 0 0 T) e) p
    q.InitialNoiseIndependent ∧ q.stateSegment H = p.stateSegment H := by
  subst K'
  exact ⟨hi, rfl⟩

/-- Eq. (E1) exactly evaluates twice the first true quartic root derivative
word at the harmonic chart centered at spring k. The original B5 density,
Gibbs partition, path observation and posterior are retained. -/
theorem nativeProfile_E1_quartic_root_word {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α k T : ℝ} (hα : 0 < α) (hk : 0 ≤ k) (hT : 0 < T)
    {H : ℝ≥0} (hH : 0 < H)
    (path : GibbsQuarticPath P (harmonicGraphMatrix (pairSimpleGraph G) α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) :
    let Γ := pairSimpleGraph G
    let K := harmonicGraphMatrix Γ α k
    let μ := P.map (path.stateSegment H)
    let obs : StatePath Site H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T [(0, 0, 1)] (α, k, 0)
      =ᵐ[μ.map obs] fun y ↦ (1/2) * nativeProfileE1Score α k T y := by
  let Γ := pairSimpleGraph G
  let K : Site → Site → ℝ := harmonicGraphMatrix Γ α k
  let μ := P.map (path.stateSegment H)
  let obs : StatePath Site H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  let A (x : StatePath Site H) := physicalActionA K T H (extendPath H.coe_nonneg x)
  let v := nativeProfileDarkVariance α k T
  let Z := 3 * 16 * (v + T/(16 * α)) ^ 2/(4 * T)
  have hpK : pairStiffness G α k = K := pairStiffness_eq_harmonicGraphMatrix G α k
  have hpK' : (pairStiffness G α k : Site → Site → ℝ) = K := hpK
  let path' : GibbsQuarticPath P (pairStiffness G α k) 0 0 T :=
    cast (congrArg (fun M : Site → Site → ℝ ↦ GibbsQuarticPath P M 0 0 T) hpK'.symm) path
  have hi' : path'.InitialNoiseIndependent := (cast_path_readback hpK'.symm path hind H).1
  have hState' : path'.stateSegment H = path.stateSegment H :=
    (cast_path_readback hpK'.symm path hind H).2
  have hR (x : StatePath Site H) : nativeGraphPathDensity Γ H.coe_nonneg x K T (α, k, 0) = 1 :=
    nativeGraphPathDensity_baseline_eq_one Γ H.coe_nonneg hα hk hT x
  have hM := nativeProfile_E1_gibbs_mean G hα hk hT path' hi' hH
  have hRate : nativeGraphPartitionRatio Γ T [(0, 0, 1)] (α, k, 0) = -Z :=
    (nativeProfile_quartic_partition_ratio_eq G hα hk hT).trans (congrArg Neg.neg hM)
  have hScore (x : StatePath Site H) :
      nativeGraphPathMixedScore Γ H.coe_nonneg x K T [(0, 0, 1)] (α, k, 0) = -A x + Z := by
    have hSlope : nativeGraphActionSlope Γ H.coe_nonneg x K T (α, k, 0) (0, 0, 1) = -A x :=
      nativeProfile_quartic_slope_eq_neg_action G α k hT x
    simp only [nativeGraphPathMixedScore, NativeMixedScorePoly.score, NativeMixedScorePoly.diff,
      NativeMixedScorePoly.eval, hSlope, hRate, neg_neg, one_mul, zero_add]
  have hK : condDistrib id obs μ =ᵐ[μ.map obs]
      Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) :=
    harmonic_graph_native_conditional_kernel Γ hα hk hT path hind hH
  filter_upwards [hK] with y hy
  let ν := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H)) y
  have hν : condDistrib id obs μ y = ν := hy
  let : IsProbabilityMeasure ν := hν ▸ inferInstanceAs (IsProbabilityMeasure (condDistrib id
    obs μ y))
  have hA : Integrable A ν := by
    have hh := physicalActionA_integrable_shifted G hα hk hT path' hi' hH y
    rw [hState'] at hh
    change Integrable (fun x ↦ physicalActionA (pairStiffness G α k) T H (extendPath
      H.coe_nonneg x)) ν at hh
    rw [hpK] at hh
    exact hh
  have hAct : (∫ x, -A x ∂ν) =
      nativeProfileFirstQuarticFromMoments α T 16 H v ((15/16) * T)
        (y ⟨0, le_rfl, H.coe_nonneg⟩) (y ⟨H, H.coe_nonneg, le_rfl⟩)
        (nativeProfileReadoutPower y 2) (nativeProfileReadoutPower y 4) - Z := by
    have hh := nativeProfile_E1_action_integral G hα hk hT path' hi' hH y
    dsimp only at hh
    rw [hState'] at hh
    change (∫ x, -physicalActionA (pairStiffness G α k) T H (extendPath H.coe_nonneg x) ∂ν)
      = _ at hh
    rw [hpK] at hh
    exact hh
  change nativeGraphConditionalMixedRootJet Γ H.coe_nonneg μ K T [(0, 0, 1)] (α, k, 0) y =
    (1/2) * nativeProfileE1Score α k T y
  rw [nativeProfile_quartic_root_word_eq_half G H.coe_nonneg μ hα hk hT]
  unfold nativeGraphConditionalMixedJet
  change 1/2 * (∫ x, nativeGraphPathDensity Γ H.coe_nonneg x K T (α, k, 0) *
    nativeGraphPathMixedScore Γ H.coe_nonneg x K T [(0, 0, 1)] (α, k, 0) ∂condDistrib id obs
      μ y) = _
  simp only [hR, hScore, one_mul]
  rw [hν]
  change 1/2 * (∫ x, (-A) x + Z ∂ν) = _
  rw [integral_add hA.neg (integrable_const Z)]
  change 1/2 * ((∫ x, -A x ∂ν) + (∫ _ : StatePath Site H, Z ∂ν)) = _
  rw [hAct, integral_const, probReal_univ, one_smul, sub_add_cancel]
  have hw : (15/16) * T = T * (1-1/(16 : ℝ)) := by ring
  rw [hw, nativeProfile_E1_from_insertions hα.ne' hT.ne' (by norm_num)]
  rfl

end C173.Call47

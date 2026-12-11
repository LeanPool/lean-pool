/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeMixedDensityWords
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FunProp

/-! # Joint pathwise continuity of the actual native mixed likelihood jets -/
@[expose] public section
noncomputable section

open MeasureTheory Set Finset
open scoped BigOperators

namespace C173.Call47
open Pathwise RootDensity Call46

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]

omit [DecidableEq ι] [Fintype ι] in
private theorem continuous_graph_clock_integral {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H)
    {f : NativeGraphParams × (ι → ℝ) → ℝ} (hf : Continuous f) :
    Continuous (fun θ ↦ ∫ t in 0..H, f (θ, extendPath hH p t)) := by
  have hproj : Continuous (projIcc 0 H hH) := continuous_projIcc
  have hx : Continuous (extendPath hH p) := (map_continuous p).comp hproj
  have hj : Continuous (Function.uncurry (fun (θ : NativeGraphParams) (t : ℝ) ↦
      f (θ, extendPath hH p t))) :=
    hf.comp (continuous_fst.prodMk (hx.comp continuous_snd))
  have h := continuous_parametric_integral_of_continuous (μ := (volume : Measure ℝ))
    hj (isCompact_Icc (α := ℝ) (a := 0) (b := H))
  simpa only [intervalIntegral.integral_of_le hH, integral_Icc_eq_integral_Ioc] using h

private theorem continuous_graph_potential_joint :
    Continuous (fun z : NativeGraphParams × (ι → ℝ) ↦ nativeGraphPotential G z.1 z.2) := by
  simp only [nativeGraphPotential, quarticPotential, harmonicGraphMatrix,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

private theorem continuous_graph_extraForce_joint (K₀ : ι → ι → ℝ) (i : ι) :
    Continuous (fun z : NativeGraphParams × (ι → ℝ) ↦
      extraForce K₀ (harmonicGraphMatrix G z.1.1 z.1.2.1) z.1.2.2 z.2 i) := by
  simp only [extraForce, Call33.deltaForce, harmonicGraphMatrix, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  fun_prop

/-- The printed full action is jointly continuous in all three chart
parameters on each fixed physical state path. The time integrals are
handled on the actual compact path horizon. -/
theorem nativeGraphFullAction_continuous {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H)
    (K₀ : ι → ι → ℝ) (T : ℝ) :
    Continuous (nativeGraphFullAction G hH p K₀ T) := by
  let x := extendPath hH p
  have hW (t : ℝ) : Continuous (fun θ : NativeGraphParams ↦
      nativeGraphPotential G θ (x t)-quarticPotential 0 0 K₀ (x t)) :=
    ((continuous_graph_potential_joint G).comp (continuous_id.prodMk continuous_const)).sub
      continuous_const
  have htr : Continuous (fun θ : NativeGraphParams ↦
      H * (∑ i, (harmonicGraphMatrix G θ.1 θ.2.1 i i-K₀ i i))/2) := by
    simp only [harmonicGraphMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hloc : Continuous (fun θ : NativeGraphParams ↦
      (3 * θ.2.2/2) * (∫ t in 0..H, radiusSq (x t))) := by fun_prop
  have hF (i : ι) : Continuous (fun z : NativeGraphParams × (ι → ℝ) ↦
      quarticForce K₀ 0 0 z.2 i) :=
    (((continuous_apply i).comp (continuous_quarticForce K₀ 0 0)).comp continuous_snd)
  have hDF : Continuous (fun z : NativeGraphParams × (ι → ℝ) ↦ ∑ i,
      extraForce K₀ (harmonicGraphMatrix G z.1.1 z.1.2.1) z.1.2.2 z.2 i *
        quarticForce K₀ 0 0 z.2 i) := continuous_finsetSum _ (fun i _ ↦
          (continuous_graph_extraForce_joint G K₀ i).mul (hF i))
  have hDD : Continuous (fun z : NativeGraphParams × (ι → ℝ) ↦ ∑ i,
      (extraForce K₀ (harmonicGraphMatrix G z.1.1 z.1.2.1) z.1.2.2 z.2 i) ^ 2) :=
    continuous_finsetSum _ (fun i _ ↦ (continuous_graph_extraForce_joint G K₀ i).pow 2)
  exact ((((((hW 0).add (hW H)).neg.div_const (2 * T)).add htr).add hloc).sub
      ((continuous_graph_clock_integral hH p hDF).div_const (2 * T))).sub
        ((continuous_graph_clock_integral hH p hDD).div_const (4 * T))

/-- The first action slope in a fixed inserted direction is jointly
continuous in the base physical chart coordinates on a fixed state
path. -/
theorem nativeGraphActionSlope_continuous {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H)
    (K₀ : ι → ι → ℝ) (T : ℝ) (v : NativeGraphParams) :
    Continuous (fun θ ↦ nativeGraphActionSlope G hH p K₀ T θ v) := by
  have hF (i : ι) : Continuous (fun z : NativeGraphParams × (ι → ℝ) ↦
      quarticForce K₀ 0 0 z.2 i) :=
    (((continuous_apply i).comp (continuous_quarticForce K₀ 0 0)).comp continuous_snd)
  have hD (i : ι) : Continuous (fun z : NativeGraphParams × (ι → ℝ) ↦
      mixedDirectionalForce (harmonicGraphMatrix G v.1 v.2.1) v.2.2 z.2 i) := by
    unfold mixedDirectionalForce
    fun_prop
  have hDF : Continuous (fun z : NativeGraphParams × (ι → ℝ) ↦ ∑ i,
      mixedDirectionalForce (harmonicGraphMatrix G v.1 v.2.1) v.2.2 z.2 i *
        (quarticForce K₀ 0 0 z.2 i +
          extraForce K₀ (harmonicGraphMatrix G z.1.1 z.1.2.1) z.1.2.2 z.2 i)) :=
    continuous_finsetSum _ (fun i _ ↦ (hD i).mul
      ((hF i).add (continuous_graph_extraForce_joint G K₀ i)))
  exact continuous_const.sub ((continuous_graph_clock_integral hH p hDF).div_const (2 * T))

/-- Division by the positive native partition preserves joint continuity
for every normalized mixed partition ratio on the physical chart. -/
theorem nativeGraphPartitionRatio_continuousOn {T amin : ℝ} (hT : 0 < T) (ha : 0 < amin)
    (w : List NativeGraphParams) {s : Set NativeGraphParams}
    (hBox : ∀ θ ∈ s, amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2) :
    ContinuousOn (nativeGraphPartitionRatio G T w) s := by
  apply (nativeGraphMixedPartitionJet_continuousOn G hT ha w hBox).div
    (nativeGraphMixedPartitionJet_continuousOn G hT ha [] hBox)
  intro θ hθ
  obtain ⟨h₁, h₂, h₃⟩ := hBox θ hθ
  exact (nativeGraphMixedPartitionJet_nil_pos G hT θ (ha.trans_le h₁) h₂ h₃).ne'

/-- Joint continuity of the unchanged normalized real B5 density at
each fixed physical path. -/
theorem nativeGraphPathDensity_continuousOn {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H)
    (K₀ : ι → ι → ℝ) {T amin : ℝ} (hT : 0 < T) (ha : 0 < amin)
    {s : Set NativeGraphParams} (hBox : ∀ θ ∈ s, amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2) :
    ContinuousOn (nativeGraphPathDensity G hH p K₀ T) s := by
  have hconst : ContinuousOn (fun _ : NativeGraphParams ↦ gibbsNormalizer 0 0 K₀ T) s :=
    continuousOn_const
  have h := hconst.div
    (nativeGraphMixedPartitionJet_continuousOn G hT ha [] hBox)
    (fun θ hθ ↦ by
      obtain ⟨h₁, h₂, h₃⟩ := hBox θ hθ
      exact (nativeGraphMixedPartitionJet_nil_pos G hT θ (ha.trans_le h₁) h₂ h₃).ne')
  have hh : ContinuousOn (fun θ ↦ Real.exp (nativeGraphFullAction G hH p K₀ T θ)) s :=
    (Real.continuous_exp.comp (nativeGraphFullAction_continuous G hH p K₀ T)).continuousOn
  have h' : ContinuousOn (fun θ ↦
      (gibbsNormalizer 0 0 K₀ T/nativeGraphMixedPartitionJet G T [] θ) *
        Real.exp (nativeGraphFullAction G hH p K₀ T θ)) s := h.mul hh
  exact h'.congr (fun θ _ ↦ by
    simp only [nativeGraphPathDensity, mixedFullStatePathDensityReal,
      nativeGraphMixedPartitionJet_nil,
      nativeGraphFullAction])

/-- Every actual mixed-word B5 derivative is jointly continuous in the
three base parameters on the same physical chart, at each fixed path.
This is pointwise joint continuity, not yet continuity of the observed
root coefficients in joint Hilbert-space norm. -/
theorem nativeGraphPathMixedDensityJet_continuousOn {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H)
    (K₀ : ι → ι → ℝ) {T amin : ℝ} (hT : 0 < T) (ha : 0 < amin)
    (w : List NativeGraphParams) {s : Set NativeGraphParams}
    (hBox : ∀ θ ∈ s, amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2) :
    ContinuousOn (fun θ ↦ nativeGraphPathDensity G hH p K₀ T θ *
      nativeGraphPathMixedScore G hH p K₀ T w θ) s := by
  have hEval (e : NativeMixedScorePoly) :
      ContinuousOn (fun θ ↦ e.eval (nativeGraphActionSlope G hH p K₀ T θ)
        (nativeGraphActionCross G hH p T) (fun w ↦ nativeGraphPartitionRatio G T w θ)) s := by
    induction e with
    | coeff _ | cross _ _ => exact continuousOn_const
    | slope v => exact (nativeGraphActionSlope_continuous G hH p K₀ T v).continuousOn
    | ratio v => exact nativeGraphPartitionRatio_continuousOn G hT ha v hBox
    | neg _ hp => exact hp.neg
    | add _ _ hp hq => exact hp.add hq
    | mul _ _ hp hq => exact hp.mul hq
  exact (nativeGraphPathDensity_continuousOn G hH p K₀ hT ha hBox).mul
    (hEval (NativeMixedScorePoly.score w))

end C173.Call47

/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeOffDiagonalPosterior
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Genuine mixed root representatives on the fixed original observation kernel -/
@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators Topology

namespace C173.Call47
open Pathwise RootDensity Call46
open Call45 (stiffnessShiftSize)

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}

namespace NativeMixedScorePoly

/-- Universal mixed root score after factoring out the square root of the
original observed density. A new direction inserts at the head; each
ratio leaf keeps its actual word of possibly distinct directions. -/
def observedScore : List NativeGraphParams → NativeMixedScorePoly
  | [] => .coeff 1
  | v::w => .add ((observedScore w).diff v)
      (.mul (.mul (.coeff (1/2)) (.ratio [v])) (observedScore w))

end NativeMixedScorePoly

variable [DecidableEq ι] (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- The actual off-diagonal mixed root coefficient of the original native
observed graph law, as a scalar representative on the fixed kernel. -/
def nativeGraphConditionalMixedRootJet {H : ℝ} (hH : 0 ≤ H)
    (μ : Measure (StatePath ι H)) [IsFiniteMeasure μ] (K₀ : ι → ι → ℝ) (T : ℝ)
    (w : List NativeGraphParams) (θ : NativeGraphParams) (y : C(Horizon H, ℝ)) : ℝ :=
  let r := nativeGraphConditionalMixedJet G hH μ K₀ T
  √(r [] θ y) * (NativeMixedScorePoly.observedScore w).eval (fun _ ↦ 0) (fun _ _ ↦ 0)
    (fun j ↦ r j θ y/r [] θ y)

/-- The original observed root is the empty mixed word. -/
theorem nativeGraphConditionalMixedRootJet_nil {H : ℝ} (hH : 0 ≤ H)
    (μ : Measure (StatePath ι H)) [IsFiniteMeasure μ] (K₀ : ι → ι → ℝ) (T : ℝ)
    (θ : NativeGraphParams) (y : C(Horizon H, ℝ)) :
    nativeGraphConditionalMixedRootJet G hH μ K₀ T [] θ y =
      √(nativeGraphConditionalMixedJet G hH μ K₀ T [] θ y) := by
  simp only [nativeGraphConditionalMixedRootJet, NativeMixedScorePoly.observedScore,
    NativeMixedScorePoly.eval, mul_one]

/-- Each exact mixed root representative is measurable in the observed
readout at a fixed chart point. -/
theorem measurable_nativeGraphConditionalMixedRootJet {H : ℝ} (hH : 0 ≤ H)
    (μ : Measure (StatePath ι H)) [IsFiniteMeasure μ] (K₀ : ι → ι → ℝ) (T : ℝ)
    (w : List NativeGraphParams) (θ : NativeGraphParams) :
    Measurable (nativeGraphConditionalMixedRootJet G hH μ K₀ T w θ) := by
  let r (j : List NativeGraphParams) := nativeGraphConditionalMixedJet G hH μ K₀ T j θ
  have hm (j : List NativeGraphParams) : Measurable (r j) :=
    measurable_nativeGraphConditionalMixedJet G hH μ K₀ T j θ
  have hE (p : NativeMixedScorePoly) : Measurable (fun y ↦
      p.eval (fun _ ↦ 0) (fun _ _ ↦ 0) (fun j ↦ r j y/r [] y)) := by
    induction p with
    | coeff _ | slope _ | cross _ _ => exact measurable_const
    | ratio j => exact (hm j).div (hm [])
    | neg _ hp => exact hp.neg
    | add _ _ hp hq => exact hp.add hq
    | mul _ _ hp hq => exact hp.mul hq
  exact (Real.continuous_sqrt.measurable.comp (hm [])).mul (hE
    (NativeMixedScorePoly.observedScore w))

/-- The exact scalar mixed root coefficients of the original native
observed density are jointly continuous in (a,k,u) at each good
observation, and affine segment derivatives insert the new direction.
All words, chart points and directions share the same conull set. -/
theorem nativeGraphConditionalMixedRootJet_joint [IsProbabilityMeasure P]
    {α κ T amin U ρmax : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (hmin : 0 < amin) (hU : 0 ≤ U) (hρmax : 0 ≤ ρmax)
    {H : ℝ≥0} (hH : 0 < H) {s : Set NativeGraphParams}
    (hsk : IsCompact s) (hsn : s.Nonempty)
    (hBox : ∀ θ ∈ s, amin ≤ θ.1 ∧ 0 ≤ θ.2.1 ∧ 0 ≤ θ.2.2 ∧ θ.2.2 ≤ U)
    (hNear : ∀ θ ∈ s, stiffnessShiftSize (harmonicGraphMatrix G α κ)
      (harmonicGraphMatrix G θ.1 θ.2.1) ≤ ρmax)
    (hMoment : 2 * (((ρmax + 2 * absEntries (harmonicGraphMatrix G α κ) * ρmax + ρmax ^
      2) / (4 * T)) *
      ((H : ℝ) + 2)) < α / (2 * T))
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) :
    let K₀ := harmonicGraphMatrix G α κ
    let μ := P.map (path.stateSegment H)
    let _ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P _
    let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    let A := nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K₀ T
    ∀ᵐ y ∂μ.map obs,
      (∀ w, ContinuousOn (fun θ ↦ A w θ y) s) ∧
      ∀ (w : List NativeGraphParams) (a v : NativeGraphParams) (q : Set ℝ), Convex ℝ q →
        (∀ t ∈ q, a + t • v ∈ s) → ∀ t ∈ q,
        HasDerivWithinAt (fun z : ℝ ↦ A w (a + z • v) y) (A (v::w) (a + t • v) y) q t := by
  let K₀ := harmonicGraphMatrix G α κ
  let μ := P.map (path.stateSegment H)
  let : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P _
  let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  let r := nativeGraphConditionalMixedJet G H.coe_nonneg μ K₀ T
  let A := nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K₀ T
  have h := nativeGraphConditionalMixedJet_joint G hα hκ hT hmin hU hρmax
    hH hsk hsn hBox hNear hMoment path hind
  filter_upwards [h] with y hy
  obtain ⟨hPos, hCont, hDer⟩ := hy
  let Z (j : List NativeGraphParams) (θ : NativeGraphParams) := r j θ y/r [] θ y
  change (∀ w, ContinuousOn (fun θ ↦ A w θ y) s) ∧ _
  refine ⟨?_, ?_⟩
  · intro w
    have hEval (p : NativeMixedScorePoly) : ContinuousOn (fun θ ↦
        p.eval (fun _ ↦ 0) (fun _ _ ↦ 0) (fun j ↦ Z j θ)) s := by
      induction p with
      | coeff _ | slope _ | cross _ _ => exact continuousOn_const
      | ratio j => exact (hCont j).div (hCont []) (fun θ hθ ↦ (hPos θ hθ).ne')
      | neg _ hp => exact hp.neg
      | add _ _ hp hq => exact hp.add hq
      | mul _ _ hp hq => exact hp.mul hq
    exact (Real.continuous_sqrt.comp_continuousOn (hCont [])).mul (hEval
      (NativeMixedScorePoly.observedScore w))
  · intro w a v q hq hLine t ht
    have hp : 0 < r [] (a + t • v) y := hPos _ (hLine t ht)
    have hJ (j : List NativeGraphParams) :
        HasDerivWithinAt (fun z ↦ r j (a + z • v) y) (r (v::j) (a + t • v) y) q t :=
      hDer j a v q hq hLine t ht
    have hZ (j : List NativeGraphParams) :
        HasDerivWithinAt (fun z ↦ Z j (a + z • v))
          (Z (v::j) (a + t • v)-Z j (a + t • v) * Z [v] (a + t • v)) q t := by
      apply ((hJ j).fun_div (hJ []) hp.ne').congr_deriv
      dsimp only [Z]
      field_simp [hp.ne']
    have hR := (hJ []).sqrt hp.ne'
    have hP := (NativeMixedScorePoly.observedScore w).eval_hasDerivWithinAt v
      (L := fun _ _ ↦ 0) (C := fun _ _ ↦ 0) (fun _ ↦ hasDerivWithinAt_const t q (0 : ℝ))
      (fun j ↦ hZ j)
    apply (hR.fun_mul hP).congr_deriv
    change _ = √(r [] (a + t • v) y) * (NativeMixedScorePoly.observedScore (v::w)).eval _ _ _
    simp only [NativeMixedScorePoly.observedScore, NativeMixedScorePoly.eval]
    let z := r [] (a + t • v) y
    change (r [v] (a + t • v) y/(2*√z)) * _ + _ = _
    have hz : r [v] (a + t • v) y/(2*√z) = √z * ((1/2) * Z [v] (a + t • v)) := by
      have hqz : 0 < √z := Real.sqrt_pos.2 hp
      field_simp [hqz.ne', hp.ne']
      rw [Real.sq_sqrt (show 0 ≤ z from hp.le)]
      exact (mul_div_cancel₀ _ hp.ne').symm
    rw [hz]
    ring

end C173.Call47

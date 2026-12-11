/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173ContinuumUnstop
public import LeanPool.C173.C173UniformStopGrid
public import LeanPool.C173.C173PhysicalSolutionGraph
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # C173 Continuum Path -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace C173

open Pathwise

noncomputable section

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
variable {P : Measure Ω} {K : ι → ι → ℝ} {g h : ι → ℝ} {T : ℝ}

/-- The bundled physical state is the sum of the original shifted and
additive-forcing segments. -/
def GibbsQuarticPath.stateSegment (path : GibbsQuarticPath P K g h T) (H : ℝ) (w : Ω) :
    StatePath ι H :=
  path.shiftedSegment H w + path.forcingSegment H w

theorem GibbsQuarticPath.stateSegment_aemeasurable (path : GibbsQuarticPath P K g h T)
    {H : ℝ} (hH : 0 < H) : AEMeasurable (path.stateSegment H) P :=
  (path.shiftedSegment_aemeasurable hH).add (path.forcingSegment_aemeasurable hH)

theorem GibbsQuarticPath.stateSegment_ae_extend (path : GibbsQuarticPath P K g h T)
    {H : ℝ} (hH : 0 < H) :
    ∀ᵐ w ∂P, ∀ s ∈ Icc 0 H, extendPath hH.le (path.stateSegment H w) s = path.state s w := by
  filter_upwards [path.shiftedSegment_ae_eval hH, path.forcingSegment_ae_eval hH] with w hy hz
  intro s hs
  rw [extendPath, projIcc_of_mem hH.le hs, stateSegment, ContinuousMap.add_apply, hy, hz]
  rfl

omit [Fintype ι] in
private theorem continuous_extendState {H : ℝ} (hH : 0 ≤ H) :
    Continuous (fun p : StatePath ι H × ℝ ↦ extendPath hH p.1 p.2) := by
  have he : Continuous (fun p : StatePath ι H × Horizon H ↦ p.1 p.2) := continuous_eval
  have hp : Continuous (fun p : StatePath ι H × ℝ ↦ (p.1, projIcc 0 H hH p.2)) :=
    continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)
  exact he.comp hp

/-- The full likelihood as a Borel function of the actual continuous state
path, using the same action as the fixed-radius limit. -/
def statePathWeight {H : ℝ} (hH : 0 ≤ H) (K : ι → ι → ℝ) (T u : ℝ)
    (x : StatePath ι H) : ℝ :=
  (gibbsNormalizer 0 0 K T / gibbsNormalizer (fun _ ↦ u) 0 K T) *
    Real.exp ((∑ i, actionUntilCoord K T u H (extendPath hH x) i) / (8 * T))

theorem continuous_statePathWeight {H : ℝ} (hH : 0 ≤ H) (K : ι → ι → ℝ) (T u : ℝ) :
    Continuous (statePathWeight hH K T u) := by
  have he (i : ι) : Continuous (fun p : StatePath ι H × ℝ ↦ extendPath hH p.1 p.2 i) :=
    (continuous_apply i).comp (continuous_extendState hH)
  have hf (i : ι) : Continuous
      (fun p : StatePath ι H × ℝ ↦ quarticForce K 0 0 (extendPath hH p.1 p.2) i) :=
    ((continuous_apply i).comp (continuous_quarticForce K 0 0)).comp (continuous_extendState hH)
  have hx (i : ι) (s : ℝ) : Continuous (fun p : StatePath ι H ↦ extendPath hH p s i) :=
    (he i).comp (continuous_id.prodMk continuous_const)
  have hA (i : ι) : Continuous (fun p : StatePath ι H ↦
      ∫ s in 0..H, (extendPath hH p s i) ^ 3 * quarticForce K 0 0 (extendPath hH p s) i) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (((he i).pow
      3).mul (hf i)) 0 H
  have hX (i : ι) (k : ℕ) : Continuous (fun p : StatePath ι H ↦
      ∫ s in 0..H, (extendPath hH p s i) ^ k) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ((he i).pow k) 0 H
  have hCoord (i : ι) : Continuous (fun p : StatePath ι H ↦
      actionUntilCoord K T u H (extendPath hH p) i) := by
    unfold actionUntilCoord
    exact (((continuous_const.mul (((hx i 0).pow 4).add ((hx i H).pow 4))).add
      (continuous_const.mul (hA i))).add (continuous_const.mul (hX i 2))).sub
      (continuous_const.mul (hX i 6))
  unfold statePathWeight
  exact continuous_const.mul (Real.continuous_exp.comp
    ((continuous_finsetSum Finset.univ fun i _ ↦ hCoord i).div_const _))

theorem nativeWeightUntil_eq_statePathWeight_ae (path : GibbsQuarticPath P K 0 0 T)
    (u : ℝ) {H : ℝ} (hH : 0 < H) :
    nativeWeightUntil path u H =ᵐ[P] fun w ↦ statePathWeight hH.le K T u (path.stateSegment
      H w) := by
  filter_upwards [path.stateSegment_ae_extend hH] with w hw
  have hA (i : ι) :
      nativeActionUntilCoord path u H w i =
        actionUntilCoord K T u H (extendPath hH.le (path.stateSegment H w)) i := by
    unfold nativeActionUntilCoord actionUntilCoord
    dsimp only
    have h0 := hw 0 ⟨le_rfl, hH.le⟩
    have h1 := hw H ⟨hH.le, le_rfl⟩
    have hI (f : (ι → ℝ) → ℝ) :
        (∫ s in 0..H, f (extendPath hH.le (path.stateSegment H w) s)) =
          ∫ s in 0..H, f (path.state s w) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hH.le] at hs
      exact congrArg f (hw s hs)
    rw [h0, h1, hI (fun x ↦ x i ^ 3 * quarticForce K 0 0 x i),
      hI (fun x ↦ x i ^ 2), hI (fun x ↦ x i ^ 6)]
  unfold nativeWeightUntil statePathWeight
  simp_rw [hA]

/-- The integral cubic forcing up to the chosen elapsed time. The
finite-radius driver continues with its original Brownian increments
after the stop. -/
def cubicCorrection {H : ℝ} (hH : 0 ≤ H) (x : StatePath ι H) (ρ : ℝ) : StatePath ι H where
  toFun t i := ∫ s in 0..min (t : ℝ) ρ, (extendPath hH x s i) ^ 3
  continuous_toFun := by
    apply continuous_pi
    intro i
    have hc : Continuous (fun s ↦ (extendPath hH x s i) ^ 3) :=
      ((continuous_apply i).comp (x.continuous.comp continuous_projIcc)).pow 3
    apply (intervalIntegral.continuous_primitive
      (μ := volume) (fun a b ↦ hc.intervalIntegrable a b) 0).comp
    exact continuous_subtype_val.min continuous_const

omit [Fintype ι] in
theorem measurable_cubicCorrection [Finite ι] {H : ℝ} (hH : 0 ≤ H) :
    Measurable (fun p : StatePath ι H × ℝ ↦ cubicCorrection hH p.1 p.2) := by
  let : Fintype ι := Fintype.ofFinite ι
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  apply Measurable.of_eval
  intro i
  apply Continuous.measurable
  let f (p : StatePath ι H × ℝ) (s : ℝ) := (extendPath hH p.1 s i) ^ 3
  have hf : Continuous f.uncurry :=
    (((continuous_apply i).comp (continuous_extendState hH)).pow 3).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  change Continuous (fun p : StatePath ι H × ℝ ↦ ∫ s in 0..min (t : ℝ) p.2, f p s)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf
    (continuous_const.min continuous_snd)

/-- The joint native initial state and corrected additive forcing. The
factor u belongs to the physical additive forcing, before dividing by the
site Brownian scale to compare with a standard Wiener law. -/
def correctedInput (path : GibbsQuarticPath P K 0 0 T) (u : ℝ) {H : ℝ} (hH : 0 ≤ H)
    (ρ : ℝ) (w : Ω) : (ι → ℝ) × StatePath ι H :=
  (path.state 0 w, path.forcingSegment H w + u • cubicCorrection hH (path.stateSegment H w) ρ)

theorem correctedInput_aemeasurable (path : GibbsQuarticPath P K 0 0 T) (u : ℝ)
    {H : ℝ} (hH : 0 < H) {ρ : Ω → ℝ} (hρ : AEMeasurable ρ P) :
    AEMeasurable (fun w ↦ correctedInput path u hH.le (ρ w) w) P := by
  let f : StatePath ι H × ℝ → StatePath ι H := fun p ↦ cubicCorrection hH.le p.1 p.2
  have hm : Measurable f := measurable_cubicCorrection (ι := ι) hH.le
  have hp : AEMeasurable (fun w ↦ (path.stateSegment H w, ρ w)) P :=
    (path.stateSegment_aemeasurable hH).prodMk hρ
  have hc : AEMeasurable (fun w ↦ cubicCorrection hH.le (path.stateSegment H w) (ρ w)) P :=
    hm.comp_aemeasurable hp
  have hf : AEMeasurable
      (fun w ↦ path.forcingSegment H w + u • cubicCorrection hH.le (path.stateSegment H w)
        (ρ w)) P :=
    (path.forcingSegment_aemeasurable hH).add (hc.const_smul u)
  exact (path.state_measurable 0 le_rfl).aemeasurable.prodMk hf

end
end C173

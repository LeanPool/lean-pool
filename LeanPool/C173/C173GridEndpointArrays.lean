/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173NativeGridArrays
public import LeanPool.C173.C173NativeCorrectedEndpoint
public import LeanPool.C173.C173Call22DenseStatePathJoin

/-! # C173 Grid Endpoint Arrays -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal Topology

namespace C173

open Pathwise

noncomputable section

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
variable {P : Measure Ω} {K : ι → ι → ℝ} {g h : ι → ℝ} {T : ℝ}

private theorem sum_fin_prefix {D : Type*} [AddCommMonoid D] (f : ℕ → D) {n k : ℕ}
    (hk : k ≤ n) :
    (∑ j : Fin n, if j.val < k then f j.val else 0) = ∑ j ∈ range k, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ if j < k then f j else 0), ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans_le hk, h⟩⟩

/-- Resample the cumulative physical forcing at the right endpoint of the
cell containing a desired fixed time. -/
def sampleGridArray (σ : ℝ) (t : ℕ → ℝ≥0) (n : ℕ) (s : ℝ)
    (z : Fin (n + 1) → (ι → ℝ)) : ι → ℝ :=
  σ • ∑ j : Fin n, if j.val < gridTimePrefix t n s then z j.succ else 0

omit [Fintype ι] [MeasurableSpace Ω] in
theorem sampleGridArray_apply (σ : ℝ) (S : Ω → (ι → ℝ)) (v : ℕ → ℝ≥0)
    (a Y : ℕ → Ω → (ι → ℝ)) (t : ℕ → ℝ≥0) {n : ℕ} {s : ℝ} (w : Ω) (i : ι)
    (hk : gridTimePrefix t n s ≤ n) :
    sampleGridArray σ t n s (gridArray S v a Y n w) i =
      σ * ∑ j ∈ range (gridTimePrefix t n s), Call01.correct (v j) (a j w) (Y j w) i := by
  simp only [sampleGridArray, gridArray, Fin.cons_succ, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply,
    Pi.zero_apply, ite_apply]
  rw [sum_fin_prefix (fun j ↦ Call01.correct (v j) (a j w) (Y j w) i) hk]

/-- A deterministic finite cylinder of the dense input code, reconstructed
from the joint start-and-increment array on the grid. -/
def sampleGridCode {H : ℝ} (d : ℕ → Horizon H) (J : Finset (Option ℕ))
    (σ : ℝ) (t : ℕ → ℝ≥0) (n : ℕ) (z : Fin (n + 1) → (ι → ℝ)) : J → ι → ℝ :=
  fun j ↦ match j.val with
    | none => z 0
    | some k => sampleGridArray σ t n (d k) z

omit [Fintype ι] in
theorem measurable_sampleGridCode {H : ℝ} (d : ℕ → Horizon H) (J : Finset (Option ℕ))
    (σ : ℝ) (t : ℕ → ℝ≥0) (n : ℕ) :
    Measurable (sampleGridCode (ι := ι) d J σ t n) := by
  apply Measurable.of_eval
  rintro ⟨j, hj⟩
  cases j with
  | none => exact measurable_pi_apply 0
  | some k =>
    apply Measurable.const_smul _ σ
    apply Finset.measurable_fun_sum
    intro j _
    by_cases hj' : j.val < gridTimePrefix t n (d k)
    · simp only [hj', ite_true]
      exact measurable_pi_apply j.succ
    · simp only [hj', ite_false]
      exact measurable_const

/-- On the nonlinear target with zero tilt height, the sampled array value
is exactly the native additive forcing at the selected grid endpoint. -/
theorem sampleGridArray_target_apply (path : GibbsQuarticPath P K g h T)
    {t : ℕ → ℝ≥0} {n : ℕ} {s : ℝ} (w : Ω) (i : ι)
    (h0 : t 0 = 0) (hz : path.noise i 0 w = 0) (hk : gridTimePrefix t n s ≤ n) :
    sampleGridArray (Real.sqrt (2 * T)) t n s
      (gridArray (path.state 0) (fun j ↦ t (j + 1)-t j) (fun _ _ ↦ 0)
        (fun j ↦ Call01.rawIncrement path (t j) (t (j + 1))) n w) i =
      additiveNoise path.noise T w (t (gridTimePrefix t n s)) i := by
  rw [sampleGridArray_apply _ _ _ _ _ _ _ _ hk]
  simp only [Call01.correct, Pi.zero_apply, mul_zero, sub_zero, Call01.rawIncrement,
    Finset.sum_range_sub (fun j ↦ path.noise i (t j) w), h0, hz, additiveNoise,
    Real.toNNReal_coe]

/-- The direct target-array reconstruction converges to its real
continuous graph input on every chosen finite dense cylinder. -/
theorem native_target_gridCode_ae_tendsto
    (path : GibbsQuarticPath P K g h T) {H : ℝ≥0} (hH : 0 < H)
    (d : ℕ → Horizon H) (J : Finset (Option ℕ)) :
    let t := uniformStopGrid H
    ∀ᵐ w ∂P, Tendsto (fun a ↦ sampleGridCode d J (Real.sqrt (2 * T)) (t a) (a + 1)
      (gridArray (path.state 0) (fun j ↦ t a (j + 1)-t a j) (fun _ _ ↦ 0)
        (fun j ↦ Call01.rawIncrement path (t a j) (t a (j + 1))) (a + 1) w)) atTop
      (𝓝 (J.restrict (Call22.denseInputCode d (path.horizonInput H w)))) := by
  let t := uniformStopGrid H
  have hH' : 0 < (H : ℝ) := by exact_mod_cast hH
  have hz : ∀ᵐ w ∂P, ∀ i, path.noise i 0 w = 0 :=
    ae_all_iff.mpr fun i ↦ (path.brownian i).eval_zero_ae_eq_zero
  dsimp only
  filter_upwards [path.pathwise H hH', path.forcingSegment_ae_eval hH', hz] with w hw hforce hw0
  rw [tendsto_pi_nhds]
  rintro ⟨j, hj⟩
  cases j with
  | none =>
      have he : path.state 0 w = path.shifted w 0 := by
        funext i
        simp [GibbsQuarticPath.state, additiveNoise, hw0]
      simpa only [sampleGridCode, gridArray, Fin.cons_zero, Finset.restrict, Call22.denseInputCode,
        GibbsQuarticPath.horizonInput, he] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ path.shifted w 0) atTop (𝓝 (path.shifted w 0)))
  | some p =>
      rw [tendsto_pi_nhds]
      intro i
      let s := d p
      have hspec (a : ℕ) := gridTimePrefix_spec s.property (uniformStopMesh_nonneg H a)
        (uniformStopGrid_strictMono hH a).monotone
        (by simp [t] : (t a 0 : ℝ) = 0) (by simp [t] : (t a (a + 1) : ℝ) = H)
        (fun j _ ↦ le_of_eq (uniformStopGrid_step H a j))
      have heq (a : ℕ) := sampleGridArray_target_apply path w i (uniformStopGrid_zero H a)
        (hw0 i) (hspec a).1
      simp only [sampleGridCode, Call22.denseInputCode, Finset.restrict,
        GibbsQuarticPath.horizonInput, hforce]
      have hp : Tendsto (fun a ↦ (t a (gridTimePrefix (t a) (a + 1) s) : ℝ)) atTop (𝓝 (s : ℝ)) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (h := fun a ↦ (s : ℝ) + uniformStopMesh H a) tendsto_const_nhds ?_
          (fun a ↦ (hspec a).2.2.1.1) (fun a ↦ by linarith only [(hspec a).2.2.2])
        simpa only [add_zero] using (tendsto_const_nhds (x := (s : ℝ))).add
          (uniformStopMesh_tendsto H)
      have hc := (continuous_apply i).comp_continuousOn hw.1
      have hlim := (hc s s.property).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hp, Eventually.of_forall (fun a ↦ ⟨s.property.1.trans (hspec a).2.2.1.1, (hspec
          a).2.2.1.2⟩)⟩)
      exact hlim.congr' (Eventually.of_forall (fun a ↦ (heq a).symm))

/-- The tilted reference arrays converge to the same cylinder functional
of the actual stopped corrected graph input. -/
theorem native_reference_gridCode_ae_tendsto
    (path : GibbsQuarticPath P K 0 0 T) (u R : ℝ) (hT : 0 < T) {H : ℝ≥0} (hH : 0 < H)
    (d : ℕ → Horizon H) (J : Finset (Option ℕ)) :
    let t := uniformStopGrid H
    ∀ᵐ w ∂P, Tendsto (fun a ↦ sampleGridCode d J (Real.sqrt (2 * T)) (t a) (a + 1)
      (gridArray (path.state 0) (fun j ↦ t a (j + 1)-t a j)
        (fun j ↦ Call11.stoppedHeight path u R H (t a j) (t a j).coe_nonneg)
        (fun j ↦ Call01.rawIncrement path (t a j) (t a (j + 1))) (a + 1) w)) atTop
      (𝓝 (J.restrict (Call22.denseInputCode d
        (correctedInput path u (NNReal.coe_nonneg H) (radiusStop path R H w) w)))) := by
  let t := uniformStopGrid H
  dsimp only
  filter_upwards [native_scaledCorrectedEndpoint_ae_tendsto path u R hT hH] with w hw
  rw [tendsto_pi_nhds]
  rintro ⟨j, hj⟩
  cases j with
  | none =>
      simpa only [sampleGridCode, gridArray, Fin.cons_zero, Finset.restrict, Call22.denseInputCode,
        correctedInput] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ path.state 0 w) atTop (𝓝 (path.state 0 w)))
  | some p =>
      rw [tendsto_pi_nhds]
      intro i
      let s := d p
      have hspec (a : ℕ) := gridTimePrefix_spec s.property (uniformStopMesh_nonneg H a)
        (uniformStopGrid_strictMono hH a).monotone
        (by simp [t] : (t a 0 : ℝ) = 0) (by simp [t] : (t a (a + 1) : ℝ) = H)
        (fun j _ ↦ le_of_eq (uniformStopGrid_step H a j))
      have heq (a : ℕ) := sampleGridArray_apply (Real.sqrt (2 * T)) (path.state 0)
        (fun j ↦ t a (j + 1)-t a j)
        (fun j ↦ Call11.stoppedHeight path u R H (t a j) (t a j).coe_nonneg)
        (fun j ↦ Call01.rawIncrement path (t a j) (t a (j + 1))) (t a) w i (hspec a).1
      simp only [sampleGridCode, Call22.denseInputCode, Finset.restrict]
      exact (hw s i).congr' (Eventually.of_forall (fun a ↦ (heq a).symm))

end
end C173

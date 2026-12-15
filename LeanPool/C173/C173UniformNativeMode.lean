/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173HarmonicNativeMesh
public import LeanPool.C173.C173HarmonicAbelNear
public import LeanPool.C173.C173UniformHarmonicMesh
public import LeanPool.C173.C173HarmonicGridGaussian

/-! # Labeled native harmonic Gaussian approximations on one uniform mesh -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace C173

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {P : Measure Ω} {K : ι → ι → ℝ} {T : ℝ}

/-- A finite harmonic row on the one common mesh, with zero coefficients
after that row's terminal prefix. -/
def uniformModeCoeff {H : ℝ≥0} (hH : 0 < H) (v : ι → ℝ) (rate : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) (m : ℕ) (j : Fin (m + 1) × ι) : ℝ :=
  if j.1.val < uniformHarmonicPrefix hH m ht then
    harmonicModeMeshCoeff (T := T) rate t v (uniformStopGrid H m) j
  else 0

variable {H : ℝ≥0} (hH : 0 < H)

private theorem uniformModeCoeff_stepSum (path : GibbsQuarticPath P K 0 0 T)
    (v : ι → ℝ) (rate : ℝ) {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) (m : ℕ) (w : Ω) :
    Call28.stepSum path (uniformStopGrid H m) (uniformModeCoeff (T := T) hH v rate ht m) w =
      ∑ j ∈ Finset.range (uniformHarmonicPrefix hH m ht),
        Call27.sourceKernel rate t (uniformStopGrid H m (j + 1)) *
          (Call27.linearMode v (additiveNoise path.noise T w (uniformStopGrid H m (j+1))) -
           Call27.linearMode v (additiveNoise path.noise T w (uniformStopGrid H m j))) := by
  let p := uniformStopGrid H m
  let k := uniformHarmonicPrefix hH m ht
  let term (j : ℕ) (i : ι) := Call27.sourceKernel rate t (p (j + 1)) *
    (v i * Real.sqrt (2 * T)) * (path.noise i (p (j + 1)) w - path.noise i (p j) w)
  have hTerm : Call28.stepSum path p (uniformModeCoeff (T := T) hH v rate ht m) w =
      ∑ j ∈ Finset.range (m+1), ∑ i, if j < k then term j i else 0 := by
    rw [Call28.stepSum, Fintype.sum_prod_type]
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ∑ i, if j < k then term j i else 0)]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    by_cases hj : j.val < k
    · have hj' : j.val < uniformHarmonicPrefix hH m ht := hj
      simp only [uniformModeCoeff, ite_eq_left hj', harmonicModeMeshCoeff, Call28.coordinateStep,
        term, p, ite_eq_left hj]
    · have hj' : ¬j.val < uniformHarmonicPrefix hH m ht := hj
      simp only [uniformModeCoeff, ite_eq_right hj', zero_mul, ite_eq_right hj]
  rw [hTerm]
  rw [← Finset.sum_subset (Finset.range_mono (uniformHarmonicPrefix_le hH m ht))
    (fun j _ hj ↦ by
      have hj' : ¬j < k := fun h ↦ hj (Finset.mem_range.mpr h)
      simp [hj'])]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < k := Finset.mem_range.mp hj
  simp only [ite_eq_left hj', Call27.linearMode, additiveNoise, Real.toNNReal_coe,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by unfold term p; ring

/-- Each selected physical eigenmode is the almost-sure limit of its
Gaussian approximations on the common uniform time mesh. -/
theorem ae_native_harmonic_uniform_mode (path : GibbsQuarticPath P K 0 0 T)
    (v : ι → ℝ) (rate : ℝ) (hK : ∀ j, (∑ i, v i * K i j) = rate * v j)
    {t : ℝ} (ht : t ∈ Icc 0 (H : ℝ)) :
    ∀ᵐ w ∂P, Tendsto
      (fun m ↦ Real.exp (-rate * t) * Call27.linearMode v (path.state 0 w) +
        Call28.stepSum path (uniformStopGrid H m) (uniformModeCoeff (T := T) hH v rate ht m) w)
      atTop (𝓝 (Call27.linearMode v (path.state t w))) := by
  have hH' : 0 < (H : ℝ) := NNReal.coe_pos.2 hH
  have hz : ∀ᵐ w ∂P, ∀ i, path.noise i 0 w = 0 :=
    ae_all_iff.mpr (fun i ↦ (path.brownian i).eval_zero_ae_eq_zero)
  filter_upwards [Call27.ae_native_mode_shift_integral path v rate hK hH',
    Call27.ae_native_mode_variation path v rate hK hH', hz] with w hw hvar hw0
  let b := fun s ↦ Call27.linearMode v (additiveNoise path.noise T w s)
  have hb : ContinuousOn b (Icc 0 (H : ℝ)) := hw.2.1
  have hb0 : b 0 = 0 := by simp [b, Call27.linearMode, additiveNoise, hw0]
  have hc := harmonic_right_grid_tendsto_near (rate := rate) ht hb
    (fun m j ↦ (uniformStopGrid H m j : ℝ)) (fun m ↦ uniformHarmonicPrefix hH m ht)
    (uniformStopMesh H) (fun m _ _ hij ↦
      NNReal.coe_le_coe.mpr ((uniformStopGrid_strictMono hH m).monotone hij))
    (fun _ ↦ by simp) (fun m ↦ (uniformHarmonicPrefix_end hH m ht).1)
    (fun m j _ ↦ (uniformStopGrid_step H m j).le)
    (fun m ↦ (uniformHarmonicPrefix_end hH m ht).2) (uniformStopMesh_tendsto H)
  have he := hvar t ht
  change Call27.linearMode v (path.state t w) =
    Real.exp (-rate * t) * Call27.linearMode v (path.state 0 w) + b t -
       ∫ s in 0..t, rate * Call27.sourceKernel rate t s * b s at he
  rw [he]
  simp_rw [uniformModeCoeff_stepSum]
  have h := (tendsto_const_nhds (x := Real.exp (-rate * t) *
    Call27.linearMode v (path.state 0 w)) (f := atTop)).add hc
  simpa only [hb0, mul_zero, sub_zero, ← add_sub_assoc, b] using h

end
end C173

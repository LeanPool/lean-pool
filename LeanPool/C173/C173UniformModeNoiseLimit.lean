/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173UniformNativeMode
public import LeanPool.C173.C173UniformHarmonicRiemann

/-! # Exact continuum covariance limits for the native mesh noise -/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace C173

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- On the shared mesh, covariance of two native noise rows converges to
the kernel product integrated up to the smaller physical time. -/
theorem uniformMode_noise_covariance_tendsto {H : ℝ≥0} (hH : 0 < H)
    {T : ℝ} (hT : 0 ≤ T) (v w : ι → ℝ) (a b : ℝ)
    {s t : ℝ} (hs : s ∈ Icc 0 (H : ℝ)) (ht : t ∈ Icc 0 (H : ℝ)) :
    Tendsto (fun m ↦ ∑ j : Fin (m + 1) × ι,
      uniformModeCoeff (T := T) hH v a hs m j * uniformModeCoeff (T := T) hH w b ht m j *
        uniformStopMesh H m) atTop
      (𝓝 ((2 * T * dotProduct v w) * (∫ u in 0..min s t,
        Call27.sourceKernel a s u * Call27.sourceKernel b t u))) := by
  let f (u : ℝ) := Call27.sourceKernel a s u * Call27.sourceKernel b t u
  let c := 2 * T * dotProduct v w
  have hf : Continuous f := by unfold f Call27.sourceKernel; fun_prop
  have hst : min s t ∈ Icc 0 (H : ℝ) :=
    ⟨le_min hs.1 ht.1, (min_le_left _ _).trans hs.2⟩
  have he (m : ℕ) :
      (∑ j : Fin (m + 1) × ι,
        uniformModeCoeff (T := T) hH v a hs m j * uniformModeCoeff (T := T) hH w b ht m j *
          uniformStopMesh H m) =
        c * ∑ j ∈ Finset.range (uniformHarmonicPrefix hH m hst),
          f (uniformStopGrid H m (j + 1)) * uniformStopMesh H m := by
    let k := uniformHarmonicPrefix hH m hst
    let d := uniformStopMesh H m
    let p := uniformStopGrid H m
    have hmin : min (uniformHarmonicPrefix hH m hs) (uniformHarmonicPrefix hH m ht) = k :=
      uniformHarmonicPrefix_min hH m hs ht
    have hj (j : Fin (m + 1)) (i : ι) :
        uniformModeCoeff (T := T) hH v a hs m (j, i) *
          uniformModeCoeff (T := T) hH w b ht m (j, i) * d =
        if j.val < k then
          ((2 * T) * (v i * w i)) * (f (p (j.val + 1)) * d) else 0 := by
      simp only [uniformModeCoeff, harmonicModeMeshCoeff, ← hmin, lt_min_iff]
      by_cases hjs : j.val < uniformHarmonicPrefix hH m hs <;>
        by_cases hjt : j.val < uniformHarmonicPrefix hH m ht
      · simp only [hjs, hjt, and_true, ite_true]
        let x := Call27.sourceKernel a s (p (j.val + 1))
        let y := Call27.sourceKernel b t (p (j.val + 1))
        change x * (v i * Real.sqrt (2 * T)) * (y * (w i * Real.sqrt (2 * T))) * d = _
        calc
          _ = (Real.sqrt (2 * T))^2 * (v i * w i) * (f (p (j.val + 1)) * d) := by
            change _ = _ * _ * (x * y * d)
            ring
          _ = _ := by rw [Real.sq_sqrt (by positivity)]
      all_goals simp [hjs, hjt]
    rw [Fintype.sum_prod_type]
    change (∑ j : Fin (m + 1), ∑ i,
      uniformModeCoeff (T := T) hH v a hs m (j, i) *
        uniformModeCoeff (T := T) hH w b ht m (j, i) * d) = _
    simp_rw [hj]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦
      ∑ i, if j < k then ((2 * T) * (v i * w i)) * (f (p (j + 1)) * d) else 0)]
    rw [← Finset.sum_subset (Finset.range_mono (uniformHarmonicPrefix_le hH m hst))
      (fun j _ h ↦ by
        have hn : ¬j < k := fun h' ↦ h (Finset.mem_range.mpr h')
        simp [hn])]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    simp only [ite_eq_left hjk, ← Finset.sum_mul, ← Finset.mul_sum, c, dotProduct, p, d]
  simp_rw [he]
  exact (uniform_harmonic_right_riemann hH hst hf.continuousOn).const_mul c

end
end C173

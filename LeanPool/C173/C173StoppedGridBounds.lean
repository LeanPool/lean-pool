/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173StoppedBulk

/-! # Deterministic and moment bounds on stopped native path grids -/

@[expose] public section

open Filter MeasureTheory Set Finset
open scoped NNReal Topology ENNReal

namespace C173

noncomputable section

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
variable {P : Measure Ω} {K : ι → ι → ℝ} {T : ℝ}

/-- Brownian square energy on the full native grid converges to elapsed time. -/
theorem nativeNoiseEnergy_tendsto (path : GibbsQuarticPath P K 0 0 T) (hT : 0 < T)
    (i : ι) {A : Type*} {l : Filter A} {τ : ℝ}
    {n : A → ℕ} {t : A → ℕ → ℝ≥0} {δ : A → ℝ}
    (ht : ∀ a, Monotone (t a)) (h0 : ∀ a, (t a 0 : ℝ) = 0)
    (hend : ∀ a, (t a (n a) : ℝ) = τ) (hδ : ∀ a, 0 ≤ δ a)
    (hm : ∀ a j, j < n a → (t a (j + 1) : ℝ) - t a j ≤ δ a)
    (hlim : Tendsto δ l (𝓝 0)) :
    TendstoInMeasure P (fun a w ↦ ∑ j ∈ range (n a),
      (nativeHarmonicCell path (t a) w i j).dw^2) l (fun _ ↦ τ) := by
  have hspan (a : A) : (t a (n a) : ℝ) - t a 0 ≤ τ := by rw [hend, h0, sub_zero]
  have hqv := Call12.native_weighted_qv_tendsto path hT i (show (0:ℝ) ≤ 1 by norm_num)
    (n := n) (t := t) (w := fun _ _ _ ↦ (1:ℝ))
    (fun a ↦ (ht a).monotoneOn _) (fun _ _ _ ↦ measurable_const)
    (fun _ _ _ ↦ Eventually.of_forall fun _ ↦ by norm_num) hspan hδ hm hlim
  have hraw (a : A) (w : Ω) :
      Call12.rawQV path i (t a) (fun _ _ ↦ 1) (n a) w =
        (∑ j ∈ range (n a), (nativeHarmonicCell path (t a) w i j).dw^2) - τ := by
    simp only [Call12.rawQV, one_mul, nativeHarmonicCell]
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun j ↦ (t a j : ℝ)), hend, h0, sub_zero]
  rw [tendstoInMeasure_iff_norm] at hqv ⊢
  simpa only [hraw, sub_zero] using hqv

/-- The greatest absolute scalar displacement on a finite grid. -/
def gridMaxIncrement (x : ℝ → ℝ) (t : ℕ → ℝ≥0) (n : ℕ) : ℝ≥0 :=
  (range n).sup fun j ↦ Real.toNNReal |x (t (j+1)) - x (t j)|

/-- A uniformly continuous scalar path has uniformly small grid displacements
on a compact window when the mesh tends to zero. -/
theorem gridMax_increment_tendsto {A : Type*} {l : Filter A} {τ : ℝ}
    {x : ℝ → ℝ} (hx : ContinuousOn x (Icc 0 τ))
    {n : A → ℕ} {t : A → ℕ → ℝ≥0} {δ : A → ℝ}
    (ht : ∀ a, Monotone (t a)) (hend : ∀ a, (t a (n a) : ℝ) = τ)
    (hm : ∀ a j, j < n a → (t a (j + 1) : ℝ) - t a j ≤ δ a)
    (hlim : Tendsto δ l (𝓝 0)) :
    Tendsto (fun a ↦ (gridMaxIncrement x (t a) (n a) : ℝ)) l (𝓝 0) := by
  refine tendsto_order.2
    ⟨fun b hb ↦ Eventually.of_forall fun _ ↦ hb.trans_le (NNReal.coe_nonneg _), ?_⟩
  intro ε hε
  obtain ⟨d, hd, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hx) (ε/2) (by positivity)
  filter_upwards [(tendsto_order.1 hlim).2 d hd] with a ha
  have hM : gridMaxIncrement x (t a) (n a) ≤ Real.toNNReal (ε/2) := by
    apply Finset.sup_le
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hp (k : ℕ) (hk : k ≤ n a) : (t a k : ℝ) ∈ Icc 0 τ := by
      refine ⟨(t a k).coe_nonneg, ?_⟩
      rw [← hend a]
      exact_mod_cast ht a hk
    have hdist : dist (t a (j+1) : ℝ) (t a j : ℝ) < d := by
      have ht' : (t a j : ℝ) ≤ (t a (j+1) : ℝ) := by exact_mod_cast ht a (Nat.le_succ j)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht')]
      exact (hm a j hj').trans_lt ha
    apply Real.toNNReal_mono
    exact le_of_lt (by simpa only [Real.dist_eq] using hmod _ (hp _ hj') _ (hp _ hj'.le) hdist)
  exact (NNReal.coe_le_coe.mpr hM).trans_lt
    (by rw [Real.coe_toNNReal _ (by positivity)]; linarith only [hε])

/-- The integrated force has square energy of order mesh for each continuous
path. A deterministic bound on that path suffices. -/
theorem gridForce_energy_bound {f : ℝ → ℝ} {τ M δ : ℝ} {n k : ℕ}
    {t : ℕ → ℝ≥0} (ht : Monotone t) (h0 : (t 0 : ℝ) = 0) (hend : (t n : ℝ) = τ)
    (hk : k ≤ n) (hδ : 0 ≤ δ)
    (hbound : ∀ s ∈ Icc (0 : ℝ) τ, ‖f s‖ ≤ M)
    (hm : ∀ j, j < n → (t (j + 1) : ℝ) - t j ≤ δ) :
    (∑ j ∈ range k, (∫ s in (t j : ℝ)..(t (j+1) : ℝ), f s)^2) ≤ M^2 * δ * τ := by
  have hrow (j : ℕ) (hj : j < k) :
      (∫ s in (t j : ℝ)..(t (j+1) : ℝ), f s)^2 ≤ M^2 * δ * ((t (j+1) : ℝ) - t j) := by
    have hΔ : 0 ≤ (t (j+1) : ℝ) - t j :=
      sub_nonneg.mpr (by exact_mod_cast ht (Nat.le_succ j))
    have hjn : j+1 ≤ n := hj.trans_le hk
    have htn : (t (j+1) : ℝ) ≤ τ := by rw [← hend]; exact_mod_cast ht hjn
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := f) (a := (t j : ℝ)) (b := (t (j+1) : ℝ)) (C := M) (fun s hs ↦ by
        rw [uIoc_of_le (sub_nonneg.mp hΔ)] at hs
        exact hbound s ⟨(t j).coe_nonneg.trans hs.1.le, hs.2.trans htn⟩)
    rw [abs_of_nonneg hΔ, Real.norm_eq_abs] at hnorm
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hnorm 2
    rw [sq_abs, mul_pow] at hsq
    refine hsq.trans ?_
    rw [mul_assoc, show ((t (j+1) : ℝ) - t j)^2 =
      ((t (j+1) : ℝ) - t j) * ((t (j+1) : ℝ) - t j) from sq _]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hm j (hj.trans_le hk)) hΔ) (sq_nonneg _)
  calc
    _ ≤ ∑ j ∈ range k, M^2 * δ * ((t (j+1) : ℝ) - t j) :=
      Finset.sum_le_sum fun j hj ↦ hrow j (Finset.mem_range.mp hj)
    _ = M^2 * δ * t k := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun j ↦ (t j : ℝ)), h0, sub_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [← hend]; exact_mod_cast ht hk) (by positivity)

/-- Exact harmonic cell displacement on an entire native grid, almost surely. -/
theorem ae_native_grid_displacement (path : GibbsQuarticPath P K 0 0 T)
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ᵐ w ∂P, ∀ {t : ℕ → ℝ≥0} {j : ℕ}, t j ≤ t (j+1) → (t (j+1) : ℝ) ≤ τ →
      ∀ i, Call02.dx (nativeHarmonicCell path t w i j) (Real.sqrt (2*T)) =
        path.state (t (j+1)) w i - path.state (t j) w i := by
  filter_upwards [ae_physical_increment_eq_noise_sub_force path.noise T K 0 0 path.shifted
    (H := τ) (path.pathwise τ hτ)] with w hi
  intro t j hj ht i
  have he := congrFun (hi (t j).coe_nonneg (by exact_mod_cast hj) ht).2 i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.toNNReal_coe] at he
  have hint := (hi (t j).coe_nonneg (by exact_mod_cast hj) ht).1
  have hproj :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).intervalIntegral_comp_comm hint
  simp only [ContinuousLinearMap.proj_apply] at hproj
  rw [← hproj] at he
  exact he.symm

end
end C173

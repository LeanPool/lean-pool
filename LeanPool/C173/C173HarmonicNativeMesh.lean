/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173Call27NativeVariation
public import LeanPool.C173.C173HarmonicAbelGrid
public import LeanPool.C173.C173Call28NativeStepKernel

/-! # Convergence of each actual harmonic mode on ordered Brownian meshes -/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace C173

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {P : Measure Ω} {K : ι → ι → ℝ} {T : ℝ}

/-- The right-sampled coefficient of a native physical mode retains the
scale of the actual site driver. -/
def harmonicModeMeshCoeff (rate t : ℝ) (v : ι → ℝ)
    (p : ℕ → ℝ≥0) {n : ℕ} (j : Fin n × ι) : ℝ :=
  Call27.sourceKernel rate t (p (j.1.val + 1)) * (v j.2 * Real.sqrt (2 * T))

private theorem harmonicModeMeshCoeff_stepSum (path : GibbsQuarticPath P K 0 0 T)
    (rate t : ℝ) (v : ι → ℝ) (p : ℕ → ℝ≥0) (n : ℕ) (w : Ω) :
    Call28.stepSum path p (harmonicModeMeshCoeff (T := T) rate t v p (n := n)) w =
      ∑ j ∈ Finset.range n, Call27.sourceKernel rate t (p (j+1)) *
        (Call27.linearMode v (additiveNoise path.noise T w (p (j+1))) -
         Call27.linearMode v (additiveNoise path.noise T w (p j))) := by
  simp only [Call28.stepSum, Fintype.sum_prod_type, harmonicModeMeshCoeff, Call28.coordinateStep]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∑ i,
    Call27.sourceKernel rate t (p (j + 1)) * (v i * Real.sqrt (2 * T)) *
      (path.noise i (p (j + 1)) w - path.noise i (p j) w))]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Call27.linearMode, additiveNoise, Real.toNNReal_coe,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Native harmonic state projection is the a.e. limit of the actual
Gaussian initial draw and its right-sampled Brownian kernel sums. -/
theorem ae_native_harmonic_mode_mesh {A : Type*} {l : Filter A}
    (path : GibbsQuarticPath P K 0 0 T)
    (v : ι → ℝ) (rate : ℝ) (hK : ∀ j, (∑ i, v i * K i j) = rate * v j)
    {H t : ℝ} (hH : 0 < H) (ht : t ∈ Icc 0 H)
    (p : A → ℕ → ℝ≥0) (n : A → ℕ) (δ : A → ℝ)
    (hp : ∀ a, Monotone (p a)) (h0 : ∀ a, p a 0 = 0)
    (hend : ∀ a, (p a (n a) : ℝ) = t)
    (hmesh : ∀ a j, j < n a → (p a (j + 1) : ℝ) - p a j ≤ δ a)
    (hδ0 : ∀ a, 0 ≤ δ a) (hδ : Tendsto δ l (𝓝 0)) :
    ∀ᵐ w ∂P, Tendsto
      (fun a ↦ Real.exp (-rate * t) * Call27.linearMode v (path.state 0 w) +
        Call28.stepSum path (p a) (harmonicModeMeshCoeff (T := T) rate t v (p a)
          (n := n a)) w) l
      (𝓝 (Call27.linearMode v (path.state t w))) := by
  have hz : ∀ᵐ w ∂P, ∀ i, path.noise i 0 w = 0 :=
    ae_all_iff.mpr (fun i ↦ (path.brownian i).eval_zero_ae_eq_zero)
  filter_upwards [Call27.ae_native_mode_shift_integral path v rate hK hH,
    Call27.ae_native_mode_variation path v rate hK hH, hz] with w hw hvar hw0
  let b := fun s ↦ Call27.linearMode v (additiveNoise path.noise T w s)
  have hb : ContinuousOn b (Icc 0 t) :=
    hw.2.1.mono fun _ hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
  have hb0 : b 0 = 0 := by simp [b, Call27.linearMode, additiveNoise, hw0]
  have hc := harmonic_right_grid_tendsto (rate := rate) ht.1 hb
    (fun a j ↦ (p a j : ℝ)) n δ (fun a _ _ hij ↦ NNReal.coe_le_coe.mpr (hp a hij))
    (fun a ↦ by simp [h0 a]) hend hmesh hδ0 hδ
  have he := hvar t ht
  change Call27.linearMode v (path.state t w) =
    Real.exp (-rate * t) * Call27.linearMode v (path.state 0 w) + b t -
       ∫ s in 0..t, rate * Call27.sourceKernel rate t s * b s at he
  rw [he]
  simp_rw [harmonicModeMeshCoeff_stepSum]
  have hv := (tendsto_const_nhds (x := Real.exp (-rate * t) *
      Call27.linearMode v (path.state 0 w)) (f := l)).add hc
  simpa only [hb0, mul_zero, sub_zero, ← add_sub_assoc, b] using hv

end
end C173

/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173HarmonicGridGaussian

/-! # Cross covariances of the native Gaussian mesh rows -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

namespace C173

noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
variable {P : Measure Ω}

/-- Cross covariance follows from the verified scalar variances by
polarization. This uses the same mesh and actual initial/noise law. -/
theorem harmonic_grid_row_covariance [IsProbabilityMeasure P]
    (K : Matrix ι ι ℝ) (hK : K.PosDef) {T : ℝ} (hT : 0 < T)
    (path : GibbsQuarticPath P K 0 0 T) (hind : path.InitialNoiseIndependent)
    {t : ℕ → ℝ≥0} (ht : Monotone t) {n : ℕ}
    (a c : ι → ℝ) (b d : Fin n × ι → ℝ) :
    let F := fun w ↦ a ⬝ᵥ path.state 0 w + Call28.stepSum path t b w
    let G := fun w ↦ c ⬝ᵥ path.state 0 w + Call28.stepSum path t d w
    cov[F, G; P] = T * (a ⬝ᵥ (K⁻¹ *ᵥ c)) +
      ∑ j, b j * d j * ((t (j.1.val + 1) : ℝ) - t j.1.val) := by
  let F := fun w ↦ a ⬝ᵥ path.state 0 w + Call28.stepSum path t b w
  let G := fun w ↦ c ⬝ᵥ path.state 0 w + Call28.stepSum path t d w
  let U := fun w ↦ (a+c) ⬝ᵥ path.state 0 w + Call28.stepSum path t (b+d) w
  have hF : MemLp F 2 P :=
    ((harmonic_grid_rows_hasGaussianLaw (J := Unit) K hK hT path hind t
      (fun _ ↦ a) (fun _ ↦ b)).eval ()).memLp_two
  have hG : MemLp G 2 P :=
    ((harmonic_grid_rows_hasGaussianLaw (J := Unit) K hK hT path hind t
      (fun _ ↦ c) (fun _ ↦ d)).eval ()).memLp_two
  have hU : U = (fun w ↦ F w + G w) := by
    funext w
    simp only [F, G, U, add_dotProduct, Call28.stepSum, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
    ring
  have hVarF := (harmonic_grid_row_moments K hK hT path hind ht a b).2
  have hVarG := (harmonic_grid_row_moments K hK hT path hind ht c d).2
  have hVarU := (harmonic_grid_row_moments K hK hT path hind ht (a+c) (b+d)).2
  change Var[U; P] = _ at hVarU
  rw [hU, variance_fun_add hF hG] at hVarU
  change Var[F; P] = _ at hVarF
  change Var[G; P] = _ at hVarG
  rw [hVarF, hVarG] at hVarU
  have hsym : c ⬝ᵥ (K⁻¹ *ᵥ a) = a ⬝ᵥ (K⁻¹ *ᵥ c) := by
    have h := Matrix.dotProduct_transpose_mulVec K⁻¹ a c
    rw [hK.inv.isHermitian.isSymm.eq] at h
    exact h.symm
  have hNoise :
      (∑ j : Fin n × ι, (b+d) j * (b+d) j * ((t (j.1.val + 1) : ℝ) - t j.1.val)) =
        (∑ j : Fin n × ι, b j * b j * ((t (j.1.val + 1) : ℝ) - t j.1.val)) +
        2 * (∑ j : Fin n × ι, b j * d j * ((t (j.1.val + 1) : ℝ) - t j.1.val)) +
        ∑ j : Fin n × ι, d j * d j * ((t (j.1.val + 1) : ℝ) - t j.1.val) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hNoise, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsym] at hVarU
  change cov[F, G; P] = _
  linarith only [hVarU]

end
end C173

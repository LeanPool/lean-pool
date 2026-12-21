/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.TwoWeights

/-! # Vanishing products of the linear parts in weights one and two -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
local notation "M" => 𝓘(ℝ,κ → ℝ)
local notation "Z" => (κ → ℝ)
local notation "ν" => (volume : Measure (κ → ℝ))
variable {V : ι → Field 𝓘(ℝ, κ → ℝ) (κ → ℝ)} {σ : κ → ℕ}
open FreeTwo

omit [Fintype ι] in
theorem DegreeOne.affine (d : DegreeOne V (Homeomorph.refl Z) (anisotropic σ))
    (j : ∀ i, 0 < σ i) (l : ∀ i, σ i ≤ 2) :
    ∃ L : ι → Z →L[ℝ] Z, (∀ i x y, value V (x+y) i = value V x i + L i y) ∧
      ∀ i k x, L i (L k x) = 0 := by
  let f (i : ι) (x : Z) := value V x i
  have c (i : ι) : ContDiff ℝ ∞ (f i) :=
    contMDiff_vectorSpace_iff_contDiff.mp (V i).property
  have s (i : ι) (a : ℝ) (p : 0 < a) (x : Z) :
      anisotropic σ a p (f i x) = a • f i (anisotropic σ a p x) := by
    have g : Scales V (anisotropic σ a p) a := (realCoordinates κ).scales (d a p)
    have h := g.push i x
    rw [mfderiv_eq_fderiv,(anisotropic σ a p).hasFDerivAt.fderiv] at h
    exact h
  let L (i : ι) := fderiv ℝ (f i) 0
  have b (i : ι) (x y : Z) : f i (x+y) = f i x + L i y :=
    affine_of_ray (c i) (fun v _ p => two_weights_ray j l (c i) (s i) v p) x y
  have e (i : ι) (x : Z) : L i x = f i x - f i 0 := by
    rw [eq_sub_iff_add_eq,add_comm,← b,zero_add]
  have g (i : ι) := triangular_of_scaling j (c i) (s i)
  refine ⟨L,b,fun i k x => ?_⟩
  rw [e i,sub_eq_zero]
  ext u
  apply g i u
  intro z hz
  rw [e k,Pi.sub_apply,Pi.zero_apply,sub_eq_zero]
  apply g k z
  intro w hw
  have := l u
  have := j w
  omega

end
end LiYau.VectorForm

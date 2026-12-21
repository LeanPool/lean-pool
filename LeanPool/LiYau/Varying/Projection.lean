/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Zoom

/-! # Projection of short trips after cutting off the generators -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
  {V : ι → VectorForm.Field 𝓘(ℝ, E) E} {W : ι → VectorForm.Field 𝓘(ℝ, F) F}
  {φ : E → F} {a s t r : ℝ} {x : E} {u : ℝ → F → ℝ}
local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,F)
local notation "S" => 𝓘(ℝ,ℝ)

variable {U : Set E} {A : ι → E → ℝ} {B : ι → F → ℝ}

variable {χ : E → ℝ} {γ : ℝ → E} {b : ι → ℝ}

theorem velocity (d : ContMDiff J L ∞ φ) (p : 0 < a)
    (h : ∀ i x, mfderiv J L φ x ((V i).val x) = a • χ x • (W i).val (φ x))
    (g : Velocity V γ (a⁻¹ * t) b) :
    Velocity W (fun s => φ (γ (a⁻¹*s))) t (fun i => χ (γ (a⁻¹*t))*b i) := by
  have j : HasDerivAt (fun s => a⁻¹*s) a⁻¹ t := by simpa using (hasDerivAt_id' t).const_mul a⁻¹
  apply (HasMFDerivAt.comp t ((d _).mdifferentiableAt (by simp)).hasMFDerivAt
    (HasMFDerivAt.comp t g j.hasFDerivAt.hasMFDerivAt)).congr_mfderiv
  ext
  let x := γ (a⁻¹*t)
  change mfderiv J L φ x (((1:ℝ)*a⁻¹) • (∑ i, b i • (V i).val x)) =
    (1:ℝ) • (∑ i, (χ x*b i) • (W i).val (φ x))
  simp only [one_mul,one_smul,map_smul,map_sum,h]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_smul]
  congr 1
  field_simp

theorem project (d : ContMDiff J L ∞ φ) (p : 0 < a)
    (j : ∀ x, |χ x| ≤ 1)
    (h : ∀ i x, mfderiv J L φ x ((V i).val x) = a • χ x • (W i).val (φ x))
    {y : E} (g : Travel V x y r) : Travel W (φ x) (φ y) (a*r) := by
  induction g with
  | join _ _ i k => rw [mul_add]; exact i.join k
  | @arc r γ q c v =>
    let f := fun s : ℝ => a⁻¹*s
    have e : MapsTo f (Icc 0 (a*r)) (Icc 0 r) := fun s hs =>
      ⟨mul_nonneg (by positivity) hs.1,(inv_mul_le_iff₀ p).mpr hs.2⟩
    have w : ContinuousOn (fun s => φ (γ (f s))) (Icc 0 (a*r)) :=
      d.continuous.comp_continuousOn (c.comp (continuous_const.mul continuous_id).continuousOn e)
    have z := Travel.arc (V:=W) (mul_nonneg p.le q) w
    simp only [f,mul_zero,inv_mul_cancel_left₀ p.ne'] at z
    apply z
    intro s hs
    obtain ⟨b,l,m⟩ := v (a⁻¹*s) ⟨mul_pos (by positivity) hs.1,(inv_mul_lt_iff₀ p).mpr hs.2⟩
    refine ⟨_,?_,velocity d p h m⟩
    simp only [mul_pow,← Finset.mul_sum]
    exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (j _))).trans l
end
end LiYau.Varying

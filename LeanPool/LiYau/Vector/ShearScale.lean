/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ShearRank

/-! # Dilation laws for constant directions and shears -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {κ ι : Type*} [Fintype κ]
local notation "M" => 𝓘(ℝ,κ → ℝ)
local notation "Z" => (κ → ℝ)
local notation "ν" => (volume : Measure (κ → ℝ))
namespace Shear
variable {V : ι → Field 𝓘(ℝ, κ → ℝ) (κ → ℝ)}
  {i j : κ} {r s : ι} {c : ℝ} {k : ℕ}
local notation "e" => Pi.basisFun ℝ κ

variable {σ : κ → ℕ}

/-- Degree-one homogeneity of the field with respect to the anisotropic dilation. -/
def law (σ : κ → ℕ) (v : Field M Z) :=
  ∀ a : ℝ, ∀ p : 0 < a, ∀ x, anisotropic σ a p (v.val x) =
    a • (v.val (anisotropic σ a p x) : Z)

theorem degree (h : ∀ i, law σ (V i)) :
    DegreeOne V (Homeomorph.refl Z) (anisotropic σ) := by
  intro a p i f c x
  let G := anisotropic σ a p
  have g : Scales V G a := by
    refine ⟨G.contDiff.contMDiff,fun k y => ?_⟩
    rw [mfderiv_eq_fderiv,G.hasFDerivAt.fderiv]
    exact h k a p y
  exact g.first i (c _)

omit [Fintype κ] in
theorem scale_axis [Finite κ] (σ : κ → ℕ) (i : κ) (a : ℝ) (p : 0 < a) :
    let _ := Fintype.ofFinite κ
    anisotropic σ a p (e i) = a^(σ i) • e i := by
  let _ := Fintype.ofFinite κ
  classical
  ext l
  by_cases q : l = i
  · subst l; simp [anisotropic_apply]
  simp [anisotropic_apply,Pi.basisFun_apply,q]

theorem law_axis (h : σ i = 1) : law σ (axis i) := by
  intro a p x
  change anisotropic σ a p (e i) = a • e i
  rw [scale_axis,h,pow_one]

theorem law_shear (h : σ i = 1) (g : σ j = k + 1) (c : ℝ) {u : Z}
    (l : ∀ a : ℝ, ∀ p : 0 < a, anisotropic σ a p u = a • u) :
    law σ (shear u i j c k) := by
  intro a p x
  change anisotropic σ a p (u + (c * x i ^ k) • e j) =
    a • (u + (c * (anisotropic σ a p x i)^k) • e j)
  rw [map_add,map_smul,l,scale_axis,g,smul_add,smul_smul,smul_smul,
    anisotropic_apply,h,pow_one,mul_pow,pow_succ]
  congr 2
  ring

theorem rank_of_axes (h : ∀ i, ∃ w : Word ι, ∃ a : ℝ, a ≠ 0 ∧
    coordinateWord V w 0 = a • e i) : BracketRank V 0 := by
  apply bracketRank_iff.mpr
  change Submodule.span ℝ (range (fun w => coordinateWord V w 0)) = ⊤
  apply top_unique
  rw [← (Pi.basisFun ℝ κ).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨w,a,p,r⟩ := h i
  apply (Submodule.smul_mem_iff _ p).mp
  rw [← r]
  exact Submodule.subset_span (mem_range_self w)

end Shear

end
end LiYau.VectorForm

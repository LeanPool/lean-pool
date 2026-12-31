/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import LeanPool.BeurlingHelson.FourierEigencharacter

/-! # Spectral characters separating moved points -/

@[expose] public section
namespace FourierBank
noncomputable section
open scoped InnerProductSpace
open Module Module.End
namespace FourierSpectralMoved
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem exists_nonzero_eigenspace_moved
    (T : E →L[ℂ] E) (hT : IsCompactOperator T) (hTs : T.IsSymmetric)
    (U : E →ₗᵢ[ℂ] E) (z : E)
    (hpos : ⟪U z - z, T (U z - z)⟫_ℂ ≠ 0) :
    ∃ μ:ℂ,μ≠0 ∧ ∃ v∈eigenspace (T:End ℂ E) μ,U v≠v := by
  classical
  by_contra! H
  let w:=U z-z
  let Q : Submodule ℂ E := ⨆ μ:ℂ,eigenspace (T:End ℂ E) μ
  have horth (μ:ℂ) (v:E) (hv:v∈eigenspace (T:End ℂ E) μ) : ⟪v,T w⟫_ℂ=0 := by
    change ⟪v,(T:End ℂ E) w⟫_ℂ=0
    rw [←hTs v w,mem_eigenspace_iff.mp hv,inner_smul_left]
    by_cases hμ:μ=0
    · simp [hμ]
    have Hfix := H μ hμ v hv
    have hw : ⟪v,w⟫_ℂ=0 := by
      change ⟪v,U z-z⟫_ℂ=0
      rw [inner_sub_right]
      have hh:=LinearIsometry.inner_map_map U v z
      rw [Hfix] at hh
      rw [hh,sub_self]
    rw [hw,mul_zero]
  have hTw : T w∈Qᗮ := by
    have hle : Q≤(ℂ ∙ T w)ᗮ := by
      apply iSup_le
      intro μ v hv
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact horth μ v hv
    rw [Submodule.mem_orthogonal]
    intro v hv
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mp (hle hv)
  have hbot : Qᗮ=⊥ := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT hTs
  rw [hbot,Submodule.mem_bot] at hTw
  apply hpos
  change ⟪w,T w⟫_ℂ=0
  rw [hTw,inner_zero_right]
/-- Extract a genuine continuous additive character from a compact symmetric
operator commuting with a strongly continuous unitary representation. The
nonzero moved quadratic form is the only extra spectral input. -/
theorem spectral_character_separates {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (U : G → E →ₗᵢ[ℂ] E)
    (hzero : ∀ v, U 0 v = v)
    (hadd : ∀ x y v, U (x + y) v = U x (U y v))
    (hcont : ∀ v, Continuous (fun x => U x v))
    (T : E →L[ℂ] E) (hT : IsCompactOperator T) (hTs : T.IsSymmetric)
    (hcomm : ∀ x v, T (U x v) = U x (T v))
    (a : G) (z : E) (hpos : ⟪U a z - z, T (U a z - z)⟫_ℂ ≠ 0) :
    ∃ χ : G→ₜ+ AddCircle (1:ℝ), χ a≠0 := by
  obtain ⟨μ,hμ,v,hv,hmoved⟩:=exists_nonzero_eigenspace_moved T hT hTs (U a) z hpos
  let W := eigenspace (T:End ℂ E) μ
  let : FiniteDimensional ℂ W := ContinuousLinearMap.finite_dimensional_eigenspace hT μ hμ
  have hInv (x:G) (y:E) (hy:y∈W) : U x y∈W := by
    apply mem_eigenspace_iff.mpr
    change T (U x y)=μ•U x y
    have H := mem_eigenspace_iff.mp hy
    change T y=μ•y at H
    rw [hcomm,H,map_smul]
  let V : G→W→ₗᵢ[ℂ]W := fun x=>
    { toLinearMap := (U x).toLinearMap.restrict (hInv x)
      norm_map' := by intro y; exact (U x).norm_map y.val }
  have hVzero (y:W) : V 0 y=y := Subtype.ext (hzero y.val)
  have hVadd (x y:G) (z:W) : V (x+y) z=V x (V y z) := Subtype.ext (hadd x y z.val)
  have hVcont (y:W) : Continuous (fun x=>V x y) := (hcont y.val).subtype_mk _
  have hVmoved : ∃ y:W,V a y≠y := by
    refine ⟨⟨v,hv⟩,?_⟩
    intro H
    exact hmoved (congrArg Subtype.val H)
  exact FourierEigencharacter.character_separates_moved V hVzero hVadd hVcont a hVmoved

end FourierSpectralMoved

end
end FourierBank

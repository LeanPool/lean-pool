/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Remainder

/-! # Exact scaled intertwining after adding the vertical fiber -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Varying
open LiYau.VectorForm
noncomputable section
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {V : ι → VectorForm.Field 𝓘(ℝ, F) F}
  {U : ι → VectorForm.Field 𝓘(ℝ, E) E}
  {Y : F × ℝ → ι → VectorForm.Field 𝓘(ℝ, E × F) (E × F)}
  {Φ : F × ℝ → E × F → F} {x : F} {n : ℕ}
local notation "J" => 𝓘(ℝ,E × F)
local notation "P" => F × ℝ
local notation "D" => E × F

variable {ψ : F × ℝ → E → F} {R : F × ℝ → ι → E → F}
  (c : ContDiff ℝ ∞ ψ.uncurry)
  (d : ∀ i, ContDiff ℝ ∞ (fun z : (F × ℝ) × E => R z.1 i z.2))

variable (j : ∀ p i z, fderiv ℝ (ψ p) z (coordinateWord U (.leaf i) z) + p.2 ^ n • R p i z =
  p.2 • coordinateWord V (.leaf i) (ψ p z))

/-- The smooth fields obtained by freezing the parameter in the higher-order lift. -/
def higherFields (V : ι → VectorForm.Field 𝓘(ℝ, F) F)
    (U : ι → VectorForm.Field 𝓘(ℝ, E) E) (n : ℕ) (p : P) (i : ι) :
    VectorForm.Field J (D) :=
  ⟨higher V U ψ R n p i,contMDiff_vectorSpace_iff_contDiff.mpr
    (freeze (f:=fun a => higher V U ψ R n a i) p (higher_smooth c d V U n i))⟩

theorem higher_fst (V : ι → VectorForm.Field 𝓘(ℝ, F) F)
    (U : ι → VectorForm.Field 𝓘(ℝ, E) E) (n : ℕ) (p : P) :
    ScaledMap (higherFields c d V U n p) U Prod.fst 1 := by
  refine ⟨contMDiff_iff_contDiff.mpr contDiff_fst,?_⟩
  intro i z
  rw [mfderiv_eq_fderiv,hasFDerivAt_fst.fderiv,one_smul]
  rfl

include j in
theorem higher_map (p : P) :
    ScaledMap (higherFields c d V U n p) V (corrected ψ n p) p.2 := by
  refine ⟨contMDiff_iff_contDiff.mpr (freeze (f:=corrected ψ n) p (corrected_smooth c n)),?_⟩
  intro i z
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (corrected ψ n p) z (higher V U ψ R n p i z) =
    p.2 • coordinateWord V (.leaf i) (corrected ψ n p z)
  have f : ContDiff ℝ ∞ (coordinateWord V (.leaf i)) :=
    contMDiff_vectorSpace_iff_contDiff.mp (V i).property
  rw [corrected_derivative c]
  simp only [higher,smul_add,← add_assoc,j]
  rw [smul_comm (p.2^n),secant_eq f,← smul_add,add_comm,sub_add_cancel]
  rfl
end
end LiYau.Varying

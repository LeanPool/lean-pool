/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Division
public import LeanPool.LiYau.Varying.Orders

/-! # Finite Taylor identities suffice for the scaled projection -/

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

/-- The discrepancy between the scaled target field and the derivative applied to the source
field. -/
def errorTerm (U : ι → VectorForm.Field 𝓘(ℝ, E) E)
    (V : ι → VectorForm.Field 𝓘(ℝ, F) F) (ψ : (P) → E → F)
    (i : ι) (q : F × E) (a : ℝ) :=
  a • coordinateWord V (.leaf i) (ψ (q.1,a) q.2) -
    fderiv ℝ (ψ (q.1,a)) q.2 (coordinateWord U (.leaf i) q.2)

include c in
theorem error_smooth (U : ι → VectorForm.Field 𝓘(ℝ, E) E)
    (V : ι → VectorForm.Field 𝓘(ℝ, F) F) (i : ι) :
    ContDiff ℝ ∞ (errorTerm U V ψ i).uncurry := by
  have g : ContDiff ℝ ∞ (coordinateWord U (.leaf i)) :=
    contMDiff_vectorSpace_iff_contDiff.mp (U i).property
  have h : ContDiff ℝ ∞ (coordinateWord V (.leaf i)) :=
    contMDiff_vectorSpace_iff_contDiff.mp (V i).property
  have a : ContDiff ℝ ∞ (fun z : (F × E) × ℝ => ((z.1.1,z.2),z.1.2)) :=
    ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk
      (contDiff_snd.comp contDiff_fst)
  exact (contDiff_snd.smul (h.comp (c.comp a))).sub
    (((partial_joint c).comp a).clm_apply (g.comp (contDiff_snd.comp contDiff_fst)))

include c in
theorem remainder_of_jets
    (h : ∀ i q, ∀ k < n, iteratedDeriv k (errorTerm U V ψ i q) 0 = 0) :
    ∃ R : (P) → ι → E → F, (∀ i, ContDiff ℝ ∞ (fun z : (P) × E => R z.1 i z.2)) ∧
      ∀ p i z, fderiv ℝ (ψ p) z (coordinateWord U (.leaf i) z) + p.2^n • R p i z =
        p.2 • coordinateWord V (.leaf i) (ψ p z) := by
  choose g b e using fun i => division (error_smooth c U V i) (h i)
  refine ⟨fun p i z => g i (p.1,z) p.2,fun i => ?_,fun p i z => ?_⟩
  · exact (b i).comp (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk
      (contDiff_snd.comp contDiff_fst))
  rw [← e]
  unfold errorTerm
  exact add_comm _ _ |>.trans (sub_add_cancel _ _)
end
end LiYau.Varying

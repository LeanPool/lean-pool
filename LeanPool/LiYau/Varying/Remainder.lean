/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Varying.Augmented

/-! # Correct a smooth error divisible by the prescribed power of the radius -/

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

/-- The parameterized map with the scaled auxiliary remainder added to its value. -/
def corrected (ψ : (P) → E → F) (n : ℕ) (p : P) (z : D) : F :=
  ψ p z.1 + p.2^n • z.2

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
include c in
theorem corrected_smooth (n : ℕ) : ContDiff ℝ ∞ (corrected ψ n).uncurry :=
  (c.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).add
    (((contDiff_snd.comp contDiff_fst).pow n).smul (contDiff_snd.comp contDiff_snd))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
include c in
theorem corrected_derivative (n : ℕ) (p : P) (z v : D) :
    fderiv ℝ (corrected ψ n p) z v = fderiv ℝ (ψ p) z.1 v.1 + p.2^n • v.2 := by
  have g := ((freeze (f:=ψ) p c).differentiable (by simp) z.1).hasFDerivAt
  have f := (g.comp z hasFDerivAt_fst).add (hasFDerivAt_snd.const_smul (p.2^n))
  change fderiv ℝ ((ψ p ∘ Prod.fst) + p.2^n • Prod.snd) z v = _
  rw [f.fderiv]
  rfl

/-- The lifted field whose second component accounts for the higher-order remainder. -/
def higher (V : ι → VectorForm.Field 𝓘(ℝ, F) F) (U : ι → VectorForm.Field 𝓘(ℝ, E) E)
    (ψ : (P) → E → F) (R : (P) → ι → E → F) (n : ℕ) (p : P) (i : ι) (z : D) : D :=
  (coordinateWord U (.leaf i) z.1, R p i z.1 + p.2 •
    secant (coordinateWord V (.leaf i)) (ψ p z.1) z.2 (p.2^n))

include c d in
theorem higher_smooth (V : ι → VectorForm.Field 𝓘(ℝ, F) F) (U : ι → VectorForm.Field 𝓘(ℝ, E) E)
    (n : ℕ) (i : ι) :
    ContDiff ℝ ∞ (fun z : (P) × (D) => higher V U ψ R n z.1 i z.2) := by
  have g : ContDiff ℝ ∞ (coordinateWord U (.leaf i)) :=
    contMDiff_vectorSpace_iff_contDiff.mp (U i).property
  have h : ContDiff ℝ ∞ (coordinateWord V (.leaf i)) :=
    contMDiff_vectorSpace_iff_contDiff.mp (V i).property
  have j : ContDiff ℝ ∞ (fun z : (P) × (D) => (z.1,z.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  exact (g.comp (contDiff_fst.comp contDiff_snd)).prodMk (((d i).comp j).add
    ((contDiff_snd.comp contDiff_fst).smul (secant_smooth h (c.comp j)
      (contDiff_snd.comp contDiff_snd) ((contDiff_snd.comp contDiff_fst).pow n))))
end
end LiYau.Varying

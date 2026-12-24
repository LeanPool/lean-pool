/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Signature.Algebra

/-! # Chain-rule identities for successive approximation errors -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
namespace LiYau.Signature
noncomputable section
open VectorForm
variable {ι : Type*} [Fintype ι] {N k : ℕ}

local notation "Z" => (Axis ι N → ℝ)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {U : ι → VectorForm.Field 𝓘(ℝ, E) E} {V : ι → VectorForm.Field 𝓘(ℝ, F) F}
  {φ : E → Axis ι N → ℝ}

variable {f : F → F} {y : F}

variable (h : ScaledMap U fields φ 1) (e : φ 0 = 0)
local notation "P" => F × ℝ

variable {G H : F × ℝ → E → F} {m : ℕ}

local notation "Ψ" => series V φ id N
variable (b : ∀ x, BracketRank U x)

/-- The discrepancy between evaluating a map on the truncated flow series and expanding the
map itself. -/
def defect (V : ι → VectorForm.Field 𝓘(ℝ, F) F) (φ : E → Axis ι N → ℝ)
    (f : F → F) (p : P) (x : E) :=
  f (series V φ id N p x) - series V φ f N p x

omit [FiniteDimensional ℝ E] in
include h in
theorem smooth_defect (V : ι → VectorForm.Field 𝓘(ℝ, F) F) (c : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (defect V φ f).uncurry :=
  (c.comp (smooth_series V h.smooth.contDiff contDiff_id N)).sub
    (smooth_series V h.smooth.contDiff c N)

omit [FiniteDimensional ℝ E] in
include h in
theorem truncation (V : ι → VectorForm.Field 𝓘(ℝ, F) F) (c : ContDiff ℝ ∞ f) (i : ι) :
    Factor (N+1) (fun p x => p.2 • series V φ (along V i f) N p x -
      horizontal U i (series V φ f N) p x) := by
  refine ⟨fun p x => term V φ (along V i f) N p.1 x,
    (smooth_term V h.smooth.contDiff (smooth_along V i c) N).comp
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd),?_⟩
  intro p x
  dsimp only [horizontal]
  rw [series_derivative h V c,sub_sub_cancel]

omit [FiniteDimensional ℝ E] in
include h in
theorem differentiated (c : ContDiff ℝ ∞ f)
    (i : ι) (p : P) (x : E) :
    horizontal U i (defect V φ f) p x =
      p.2 • defect V φ (along V i f) p x +
      (p.2 • series V φ (along V i f) N p x - horizontal U i (series V φ f N) p x) -
      fderiv ℝ f (Ψ p x) (p.2 • along V i id (Ψ p x) - horizontal U i (Ψ) p x) := by
  have smoothIdentity := Varying.freeze (f := Ψ) p
    (smooth_series V h.smooth.contDiff contDiff_id N)
  have g := smoothIdentity.differentiable (by simp) x
  have d := (Varying.freeze (f:=series V φ f N) p
    (smooth_series V h.smooth.contDiff c N)).differentiable
    (by simp) x
  have t := (c.differentiable (by simp) _).hasFDerivAt.comp x g.hasFDerivAt
  have a : defect V φ f p = f ∘ Ψ p - series V φ f N p := rfl
  let direction : E := (U i).val x
  change fderiv ℝ (defect V φ f p) x direction =
    p.2 • defect V φ (along V i f) p x +
      (p.2 • series V φ (along V i f) N p x - fderiv ℝ (series V φ f N p) x direction) -
      fderiv ℝ f (Ψ p x) (p.2 • along V i id (Ψ p x) - fderiv ℝ (Ψ p) x direction)
  rw [a, (t.sub d.hasFDerivAt).fderiv]
  have r (L M : E →L[ℝ] F) (z : E) : (L-M) z = L z - M z := rfl
  simp only [defect,along,fderiv_id,ContinuousLinearMap.id_apply,map_sub,map_smul,smul_sub,
    ContinuousLinearMap.comp_apply,r]
  abel

end
end LiYau.Signature

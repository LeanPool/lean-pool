/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Signature.Term

/-! # Polynomial evaluation of smooth functions on the truncated model -/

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

/-- The truncated signature expansion of the map at the given starting point and scale. -/
def series (V : ι → VectorForm.Field 𝓘(ℝ, F) F) (φ : E → Axis ι N → ℝ)
    (f : F → F) (m : ℕ) (p : P) (x : E) :=
  ∑ j ∈ Finset.range (m+1), p.2^j • term V φ f j p.1 x

omit [FiniteDimensional ℝ E] in
theorem smooth_series (V : ι → VectorForm.Field 𝓘(ℝ, F) F)
    (g : ContDiff ℝ ∞ φ) (c : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (series V φ f m).uncurry :=
  ContDiff.sum (s:=Finset.range (m+1)) fun j _ => ((contDiff_snd.comp contDiff_fst).pow j).smul
    ((smooth_term V g c j).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
include e in
theorem series_origin (V : ι → VectorForm.Field 𝓘(ℝ, F) F) (f : F → F) (m : ℕ) (p : P) :
    series V φ f m p 0 = f p.1 := by
  rw [series,Finset.sum_range_succ']
  simp [term_origin V e,term_zero]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem series_zero (V : ι → VectorForm.Field 𝓘(ℝ, F) F) (φ : E → Axis ι N → ℝ)
    (f : F → F) (m : ℕ) (y : F) (x : E) :
    series V φ f m (y,0) x = f y := by
  rw [series,Finset.sum_range_succ']
  simp [term_zero]

omit [FiniteDimensional ℝ E] in
include h in
theorem series_derivative (V : ι → VectorForm.Field 𝓘(ℝ, F) F)
    (c : ContDiff ℝ ∞ f) (i : ι) (p : P) (x : E) :
    fderiv ℝ (series V φ f N p) x ((U i).val x) =
      p.2 • series V φ (along V i f) N p x -
        p.2^(N+1) • term V φ (along V i f) N p.1 x := by
  have d (k) : DifferentiableAt ℝ (term V φ f k p.1) x :=
    (Varying.freeze (f:=term V φ f k) p.1
      (smooth_term V h.smooth.contDiff c k)).differentiable (by simp) x
  have j (k) := (d k).hasFDerivAt.const_smul (p.2^k)
  let direction : E := (U i).val x
  change fderiv ℝ (fun z => ∑ k ∈ Finset.range (N+1), (p.2^k • term V φ f k p.1) z)
    x direction = _
  rw [fderiv_fun_sum (fun k _ => (j k).differentiableAt),sum_apply,Finset.sum_range_succ']
  have t (r : ℝ) (L : E →L[ℝ] F) (z : E) : (r • L) z = r • L z := rfl
  have v : term V φ f 0 p.1 = fun _ => f p.1 := funext (term_zero V φ f p.1)
  simp only [fun k => (j k).fderiv,t]
  have constantDerivative : fderiv ℝ (fun _ : E => f p.1) x = 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) (f p.1) x).fderiv
  simp only [v, pow_zero, one_smul, constantDerivative, zero_apply, add_zero]
  rw [series,Finset.sum_range_succ,smul_add,pow_succ',mul_smul]
  simp only [add_sub_cancel_right,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have derivative : fderiv ℝ (term V φ f (k + 1) p.1) x direction =
      term V φ (along V i f) k p.1 x := term_derivative V h (Finset.mem_range.mp hk) f i p.1 x
  rw [derivative, pow_succ', mul_smul]

end
end LiYau.Signature

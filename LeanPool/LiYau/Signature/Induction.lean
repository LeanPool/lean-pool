/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Signature.Defect

/-! # All smooth functions agree with their word expansions to the truncation order -/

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

include h in
omit [FiniteDimensional ℝ E] in
theorem field_error (l : m ≤ N)
    (ih : ∀ f : F → F, ContDiff ℝ ∞ f → Factor m (defect V φ f)) (i : ι) :
    Factor (m+1) (fun p x => p.2 • along V i id (Ψ p x) - horizontal U i (Ψ) p x) := by
  have t := (ih _ (smooth_along V i contDiff_id)).radius.add
    ((truncation h V contDiff_id i).lower (Nat.succ_le_succ l))
  simpa only [defect,smul_sub,sub_add_sub_cancel] using t

include h e b in
theorem expansion (V : ι → VectorForm.Field 𝓘(ℝ, F) F) (l : m ≤ N + 1) :
    ∀ f : F → F, ContDiff ℝ ∞ f → Factor m (defect V φ f) := by
  induction m with
  | zero => exact fun _ c => Factor.zero (smooth_defect h V c)
  | succ m ih =>
    have j := ih (by omega)
    intro f c
    refine raise_order b (j f c) (fun p => ?_) (fun i => ?_)
    · simp [defect,series_origin e]
    have a := (j _ (smooth_along V i c)).radius
    have d := (truncation h V c i).lower l
    have t := (field_error h (by omega) j i).apply
      (L:=fun p x => fderiv ℝ f (series V φ id N p x))
      ((c.fderiv_right (by simp)).comp (smooth_series V h.smooth.contDiff contDiff_id N))
    rw [funext fun p => funext (differentiated (V:=V) h c i p)]
    exact (a.add d).sub t

end
end LiYau.Signature

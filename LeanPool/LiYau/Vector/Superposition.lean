/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic.Monotonicity.Lemmas

/-! # Smooth superposition on continuous paths with the supremum norm -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace LiYau.VectorForm
noncomputable section
namespace SmoothODE
universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Compose a continuous path with a continuous map pointwise. -/
def applyPath : C(K,E →L[ℝ] F) →L[ℝ] C(K,E) →L[ℝ] C(K,F) := by
  let op (A : C(K,E →L[ℝ] F)) (v : C(K,E)) : C(K,F) :=
    ⟨fun i => (A i) (v i),A.continuous.clm_apply v.continuous⟩
  let L := LinearMap.mk₂ ℝ op (by intros; ext; simp [op]) (by intros; ext; simp [op])
    (by intros; ext; simp [op]) (by intros; ext; simp [op])
  refine LinearMap.mkContinuous₂ (𝕜:=ℝ) (𝕜₂:=ℝ) (𝕜₃:=ℝ)
    (E:=C(K,E →L[ℝ] F)) (F:=C(K,E)) (G:=C(K,F)) L 1 (fun A v => ?_)
  rw [one_mul]
  apply ((op A v).norm_le (by positivity)).mpr
  intro i
  exact ((A i).le_opNorm _).trans (mul_le_mul (A.norm_coe_le_norm i)
    (v.norm_coe_le_norm i) (norm_nonneg _) (norm_nonneg A))

theorem hasFDeriv_postcomp (f : C(E, F)) (D : C(E, E →L[ℝ] F))
    (d : ∀ x, HasFDerivAt f (D x) x) (u : C(K, E)) :
    HasFDerivAt f.comp (applyPath (D.comp u)) u := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c p
  obtain ⟨r,q,h⟩ :=
    (Metric.continuousAt_iff (f:=(D.comp : C(K,E) → C(K,E →L[ℝ] F))) (a:=u)).mp
    ((ContinuousMap.continuous_postcomp D).continuousAt (x:=u)) c p
  filter_upwards [ball_mem_nhds u q] with v j
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro i
  let L := ContinuousMap.evalCLM ℝ (M:=E) i
  have g (w : C(K,E)) : HasFDerivAt (f ∘ L) ((D (w i)).comp L) w :=
    (d (L w)).comp w (L.hasFDerivAt)
  have b (w : C(K,E)) (k : w ∈ ball u r) :
      ‖fderiv ℝ (f ∘ L) w - (D (u i)).comp L‖ ≤ c := by
    rw [(g w).fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ p.le
    intro z
    have m : ‖D (w i) - D (u i)‖ ≤ c :=
      ((D.comp w - D.comp u).norm_coe_le_norm i).trans (by
        rw [← dist_eq_norm]; exact (h k).le)
    exact ((D (w i) - D (u i)).le_opNorm (z i)).trans
      (mul_le_mul m (z.norm_coe_le_norm i) (norm_nonneg _) p.le)
  exact (convex_ball u r).norm_image_sub_le_of_norm_fderiv_le'
    (fun w _ => (g w).differentiableAt) b (mem_ball_self q) j

theorem smooth_postcomp (f : C(E, F)) (d : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (f.comp : C(K,E) → C(K,F)) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero => simpa using (ContinuousMap.continuous_postcomp (X:=K) f)
  | succ n ih =>
    obtain ⟨b,h⟩ := contDiff_infty_iff_fderiv.mp d
    let D : C(E,E →L[ℝ] F) := ⟨_,h.continuous⟩
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    exact ⟨_,applyPath.contDiff.comp (ih D h),
      hasFDeriv_postcomp f D (fun x => (b x).hasFDerivAt)⟩

end SmoothODE
end
end LiYau.VectorForm

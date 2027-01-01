/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.HeatWeak

/-! # Kernel rows from fixed-time continuity and Chapman–Kolmogorov -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet}

/-- Assumption `ass:analytic` (c) for the heat evolution constructed from the form.
The representation is an equality of L² classes, with no common exceptional set. -/
structure Kernel (h : D.IsDirichlet) (p : ℝ → X → X → ℝ) : Prop where
  pos : ∀ t > 0, ∀ x y, 0 < p t x y
  symm : ∀ t > 0, ∀ x y, p t x y = p t y x
  spatial : ∀ t > 0, Continuous (fun q : X × X => p t q.1 q.2)
  ck : ∀ s > 0, ∀ t > 0, ∀ x y, p (s+t) x y = ∫ z, p s x z * p t z y ∂μ
  represents : ∀ t > 0, ∀ f : Lp ℝ 2 μ,
    ⇑(h.heat t f) =ᵐ[μ] fun x => ∫ y, p t x y * f y ∂μ

namespace Kernel
variable {p : ℝ → X → X → ℝ} (K : h.Kernel p)

include K in
omit [OpensMeasurableSpace X] in
theorem square {t : ℝ} (ht : 0 < t) (x : X) :
    Integrable (fun y => p t x y ^ 2) μ := by
  have a : (∫ y, p t x y ^ 2 ∂μ) = p (t+t) x x := by
    rw [K.ck _ ht _ ht]
    exact integral_congr_ae (Eventually.of_forall fun y => by dsimp; rw [K.symm t ht y x,sq])
  by_contra hn
  exact (K.pos _ (add_pos ht ht) x x).ne' (a.symm.trans (integral_undef hn))

include K in
theorem mem {t : ℝ} (ht : 0 < t) (x : X) : MemLp (p t x) 2 μ := by
  have c : Continuous (p t x) :=
    (K.spatial t ht).comp (continuous_const.prodMk continuous_id)
  exact (memLp_two_iff_integrable_sq c.aestronglyMeasurable).mpr (K.square ht x)

/-- The L² representative of a kernel row at positive time, extended by zero elsewhere. -/
def row (t : ℝ) (x : X) : Lp ℝ 2 μ :=
  if ht : 0 < t then (K.mem ht x).toLp _ else 0

theorem row_ae {t : ℝ} (ht : 0 < t) (x : X) : ⇑(K.row t x) =ᵐ[μ] p t x := by
  rw [row, dite_eq_left ht]
  exact (K.mem ht x).coeFn_toLp

theorem row_inner {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : X) :
    inner ℝ (K.row s x) (K.row t y) = p (s+t) x y := by
  rw [L2.inner_def,K.ck _ hs _ ht]
  apply integral_congr_ae
  filter_upwards [K.row_ae hs x,K.row_ae ht y] with z hx hy
  rw [hx,hy,K.symm t ht z y]
  simp [RCLike.inner_apply,mul_comm]

theorem row_dist {t : ℝ} (ht : 0 < t) (x y : X) :
    dist (K.row t x) (K.row t y) ^ 2 = p (t+t) x x - 2*p (t+t) x y + p (t+t) y y := by
  rw [dist_eq_norm,norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, K.row_inner ht ht, K.row_inner ht ht, K.row_inner ht ht]

theorem row_continuous {t : ℝ} (ht : 0 < t) : Continuous (K.row t) := by
  have c := K.spatial _ (add_pos ht ht)
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
  have e : Continuous (fun y => dist (K.row t y) (K.row t x) ^ 2) := by
    simp_rw [K.row_dist ht]
    exact ((c.comp (continuous_id.prodMk continuous_id)).sub
      (continuous_const.mul (c.comp (continuous_id.prodMk continuous_const)))).add continuous_const
  have k (a b : Lp ℝ 2 μ) : Real.sqrt (dist a b ^ 2) = dist a b := Real.sqrt_sq dist_nonneg
  simpa [k] using (e.sqrt.tendsto x)

theorem heat_version {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 μ) :
    ⇑(h.heat t f) =ᵐ[μ] fun x => inner ℝ f (K.row t x) := by
  apply (K.represents t ht f).trans
  refine Eventually.of_forall fun x => ?_
  dsimp
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [K.row_ae ht x] with y hy
  rw [hy]
  simp [RCLike.inner_apply]

include K in
theorem continuous_version {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 μ) :
    ∃ g : X → ℝ, Continuous g ∧ ⇑(h.heat t f) =ᵐ[μ] g :=
  ⟨_,continuous_const.inner (K.row_continuous ht), K.heat_version ht f⟩

theorem heat_row {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : X) :
    h.heat t (K.row s x) = K.row (s+t) x := by
  apply Lp.ext
  apply (K.heat_version ht _).trans
  apply EventuallyEq.trans _ (K.row_ae (add_pos hs ht) x).symm
  exact Eventually.of_forall (K.row_inner hs ht x)

end Kernel
end
end LiYau.FormData.IsDirichlet

/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PartCK
public import LeanPool.LiYau.Form.HeatCeiling

/-! # The cut-off estimate for the killed kernel -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {U V : Set X} {f g : X → ℝ}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
    {a b : F}

/-- Bounded generator for a representative, with sign convention A = -L. -/
def GeneratorBound (D : FormData μ F) (f : X → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∃ u v : Lp ℝ 2 μ, ⇑u =ᵐ[μ] f ∧ D.HasOperator u v ∧ ∀ᵐ x ∂μ, |v x| ≤ C

theorem part_operator (i : MeasurableSet U) {u v : Lp ℝ 2 μ} (l : D.HasOperator u v)
    (e : ⇑u =ᵐ[μ] f) (c : Continuous f) (k : HasCompactSupport f) (j : tsupport f ⊆ U) :
    (D.part i).HasOperator (cutL2 i u) (cutL2 i v) := by
  obtain ⟨a,rfl,r⟩ := l
  have t : a ∈ D.partCore U :=
    ⟨_,c,e,tsupport f,k.isCompact,j,fun _ hx => image_eq_zero_of_notMem_tsupport hx⟩
  refine ⟨⟨a,partCore_le D U t⟩,rfl,fun w => ?_⟩
  exact (r w.val).trans (cutL2_inner i _ _ (part_zero w.property)).symm

namespace IsDirichlet
variable [CompleteSpace F] (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X] [μ.Regular]
variable {s t C : ℝ} (o : IsOpen U) {u v : Lp ℝ 2 μ}

theorem killed_duhamel (l : D.HasOperator u v)
    (e : ⇑u =ᵐ[μ] f) (c : Continuous f) (k : HasCompactSupport f) (j : tsupport f ⊆ U)
    (b : ∀ᵐ x ∂μ, |v x| ≤ C) (hc : 0 ≤ C) (ht : 0 < t) :
    ∀ᵐ x ∂μ.restrict U, f x - t * C ≤ h.killed o t u x := by
  have a : ∀ᵐ x ∂subMeasure μ U, cutL2 o.measurableSet v x ≤ C := by
    filter_upwards [cutL2_ae o.measurableSet v,
      (ae_restrict_iff_subtype o.measurableSet).mp (ae_restrict_of_ae b)] with x hx hy
    rw [hx]
    exact (le_abs_self _).trans hy
  have q := (h.part_dirichlet o).heat_duhamel_lower ht hc (part_operator _ l e c k j) a
  change ∀ᵐ x ∂subMeasure μ U, cutL2 o.measurableSet u x - t * C ≤
    h.partHeat o t (cutL2 o.measurableSet u) x at q
  rw [← h.cut_killed o ht] at q
  apply (ae_restrict_iff_subtype o.measurableSet).mpr
  filter_upwards [q,cutL2_ae o.measurableSet u,cutL2_ae o.measurableSet (h.killed o t u),
    (ae_restrict_iff_subtype o.measurableSet).mp (ae_restrict_of_ae e)] with x hx hy hz he
  rwa [hy,hz,he] at hx

variable {h} {o} {p : ℝ → X → X → ℝ} {K : h.Kernel p}
namespace Kernel
namespace KilledRows
variable (R : KilledRows h K o) [SigmaFinite μ] [μ.IsOpenPosMeasure]

theorem integrable (ht : 0 < t) (x : X) : Integrable (R.kernel t x) μ := by
  apply (K.integrable ht x).mono' (R.mem ht x).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (R.nonneg _ _ _)]
  exact R.dominated ht x y

theorem duhamel (c : Continuous f) (a : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (k : HasCompactSupport f)
    (j : tsupport f ⊆ U) (l : D.GeneratorBound f C) (ht : 0 < t) :
    ∀ᵐ x ∂μ, f x = 1 → 1 - t * C ≤ ∫ y in U, R.kernel t x y ∂μ := by
  obtain ⟨hc,u,v,e,b,r⟩ := l
  filter_upwards [(ae_restrict_iff' o.measurableSet).mp (h.killed_duhamel o b e c k j r hc ht),
    R.represents_kernel ht u] with x hx hy he
  have i : x ∈ U := j (subset_tsupport f (show f x ≠ 0 by rw [he]; norm_num))
  have g := hx i
  rw [he,hy] at g
  apply g.trans
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y h' => by rw [R.symm,R.zero _ h'])]
  apply integral_mono_ae ((R.mem ht x).integrable_mul (Lp.memLp u)) (R.integrable ht x)
  filter_upwards [e] with y ey
  rw [Pi.mul_apply,ey]
  exact mul_le_of_le_one_right (R.nonneg _ _ _) (a y).2

end KilledRows
end Kernel
end IsDirichlet
end
end LiYau.FormData

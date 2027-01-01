/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Tight

/-! # The semigroup started at an earlier slice is dominated by the solution -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t a b c A Λ δ : ℝ} {S : Set ℝ}
  {v : ℝ → X → ℝ} {E : Set X}
namespace Kernel
include K m

open scoped ENNReal

/-- Propagate a nonnegative extended-valued function by the heat kernel. -/
def propagate (μ : Measure X) (p : ℝ → X → X → ℝ) (t : ℝ) (w : X → ℝ≥0∞) (x : X) :=
  ∫⁻ y, ENNReal.ofReal (p t x y) * w y ∂μ

omit m [CompleteSpace X] [μ.IsOpenPosMeasure] [μ.Regular] [LocallyCompactSpace X] in
theorem propagate_measurable (ht : 0 < t) {w : X → ℝ≥0∞} (e : Measurable w) :
    Measurable (propagate μ p t w) :=
  ((K.spatial t ht).measurable.ennreal_ofReal.mul (e.comp measurable_snd)).lintegral_prod_right'

theorem propagate_set (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (z : X) (q : D.PatchWindow v S)
    (ha : a ∈ S) (hb : b ∈ S) (ab : a < b)
    (j : Bornology.IsBounded E) (i : MeasurableSet E) :
    (∫⁻ y in E, propagate μ p (b-a) (fun x => ENNReal.ofReal (v a x)) y ∂μ) ≤
      ∫⁻ y in E, ENNReal.ofReal (v b y) ∂μ := by
  obtain ⟨I,J,B⟩ := K.set_compare h d m hA hΛ hδ L z q ha hb ab j i
  have ht := sub_pos.mpr ab
  have P (x : X) : Integrable (fun y => p (b-a) y x) (μ.restrict E) := by
    simp_rw [K.symm _ ht _ x]
    exact (K.integrable ht x).integrableOn
  have N (x : X) : ∀ᵐ y ∂μ.restrict E, 0 ≤ p (b-a) y x :=
    Eventually.of_forall fun _ => (K.pos _ ht _ _).le
  have M := (K.spatial _ ht).measurable.ennreal_ofReal.mul
    ((q.1 a ha).1.ennreal_ofReal.comp (measurable_snd (α := X)))
  unfold propagate
  rw [lintegral_lintegral_swap M.aemeasurable,← ofReal_integral_eq_lintegral_ofReal I
    (ae_restrict_of_ae ((q.1 b hb).2.mono fun _ hy => hy.le))]
  apply le_trans _ (ENNReal.ofReal_le_ofReal B)
  rw [ofReal_integral_eq_lintegral_ofReal J ((q.1 a ha).2.mono fun x hx =>
    mul_nonneg (integral_nonneg_of_ae (N x)) hx.le)]
  apply le_of_eq
  apply lintegral_congr
  intro x
  rw [lintegral_mul_const _ (show Measurable (fun y => ENNReal.ofReal (p (b-a) y x)) from
    ((K.spatial _ ht).comp (continuous_id.prodMk continuous_const)).measurable.ennreal_ofReal),
    ENNReal.ofReal_mul (integral_nonneg_of_ae (N x)),
    ofReal_integral_eq_lintegral_ofReal (P x) (N x)]

theorem propagate_le (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (z : X) (q : D.PatchWindow v S)
    (ha : a ∈ S) (hb : b ∈ S) (ab : a < b) :
    ∀ᵐ x ∂μ, propagate μ p (b-a) (fun y => ENNReal.ofReal (v a y)) x ≤ ENNReal.ofReal (v b x) := by
  have B (n : ℕ) : ∀ᵐ x ∂μ, x ∈ ball z n →
      propagate μ p (b-a) (fun y => ENNReal.ofReal (v a y)) x ≤ ENNReal.ofReal (v b x) := by
    apply (ae_restrict_iff' measurableSet_ball).mp
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (K.propagate_measurable h (sub_pos.mpr ab) (q.1 a ha).1.ennreal_ofReal)
    intro E i _
    rw [Measure.restrict_restrict i]
    exact K.propagate_set h d m hA hΛ hδ L z q ha hb ab
      (isBounded_ball.subset inter_subset_right) (i.inter measurableSet_ball)
  filter_upwards [ae_all_iff.mpr B] with x hx
  obtain ⟨n,hn⟩ := exists_nat_gt (dist x z)
  exact hx n hn
end Kernel
end
end LiYau.FormData.IsDirichlet

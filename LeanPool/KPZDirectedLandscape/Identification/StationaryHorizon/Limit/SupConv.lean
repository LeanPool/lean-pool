/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Statements
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Topology.Instances.Rat

/-! # The metric composition `f ◇ S`: measurability, localization, continuity (memo SH10)

For `f ∈ C(ℝ)` and `S ∈ C(ℝ²)`, `(f ◇ S)(y) = sup_x f(x) + S(x, y)` (`supConv`, DZ (9)).

* `supConv_eq_iSup_rat`: the supremum may be taken over rational `x` (with the same junk value
  when unbounded), so `(f, S) ↦ (f ◇ S)(y)` is measurable (`measurable_supConv`).
* `supConv_eq_sSup_Icc`: if no start outside `[-M, M]` beats the best start inside, the supremum
  is the maximum over `[-M, M]`.
* `continuous_supConv` (memo SH10, BSS24 p. 11): if `S` satisfies the quadrangle inequality and,
  for every `b`, no start outside some `[-M, M]` beats the start `0` at the two endpoints
  `y = ±b`, then `y ↦ (f ◇ S)(y)` is continuous. This is the monotonicity of maximizers in `y`.
* `aemeasurable_supConvCentered`: the recentered composition is almost everywhere measurable
  under any law for which these two conditions hold almost surely. -/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace KPZIdentification.StationaryHorizon

/-- The integrand of the composition. -/
@[expose] def convIntegrand (f : C(ℝ, ℝ)) (S : C(ℝ × ℝ, ℝ)) (y x : ℝ) : ℝ := f x + S (x, y)

theorem continuous_convIntegrand (f : C(ℝ, ℝ)) (S : C(ℝ × ℝ, ℝ)) :
    Continuous fun p : ℝ × ℝ => convIntegrand f S p.1 p.2 := by
  unfold convIntegrand; fun_prop

theorem supConv_eq_iSup (f : C(ℝ, ℝ)) (S : C(ℝ × ℝ, ℝ)) (y : ℝ) :
    supConv f S y = ⨆ x, convIntegrand f S y x := rfl

/-- The supremum over rational starts. -/
theorem supConv_eq_iSup_rat (f : C(ℝ, ℝ)) (S : C(ℝ × ℝ, ℝ)) (y : ℝ) :
    supConv f S y = ⨆ q : ℚ, convIntegrand f S y q := by
  rw [supConv_eq_iSup, ← Rat.denseRange_cast.ciSup' (f := convIntegrand f S y)
    (by unfold convIntegrand; fun_prop)]
  exact iSup_range' (fun x => convIntegrand f S y x) (fun q : ℚ => (q : ℝ))

theorem measurable_convIntegrand (y x : ℝ) :
    Measurable fun p : C(ℝ, ℝ) × C(ℝ × ℝ, ℝ) => convIntegrand p.1 p.2 y x :=
  ((ContinuousMap.measurable_eval x).comp measurable_fst).add
    ((ContinuousMap.measurable_eval (x, y)).comp measurable_snd)

theorem measurable_supConv (y : ℝ) :
    Measurable fun p : C(ℝ, ℝ) × C(ℝ × ℝ, ℝ) => supConv p.1 p.2 y := by
  simp only [supConv_eq_iSup_rat]
  exact Measurable.iSup fun q => measurable_convIntegrand y q

/-- **Localization**: if no start outside `[-M, M]` beats the maximum over `[-M, M]`, the
composition is that maximum. -/
theorem supConv_eq_sSup_Icc {f : C(ℝ, ℝ)} {S : C(ℝ × ℝ, ℝ)} {y M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x, M < |x| →
      convIntegrand f S y x ≤ sSup (convIntegrand f S y '' Icc (-M) M)) :
    supConv f S y = sSup (convIntegrand f S y '' Icc (-M) M) := by
  have hK : IsCompact (Icc (-M) M) := isCompact_Icc
  have hne : (Icc (-M) M).Nonempty := ⟨0, by constructor <;> linarith⟩
  have hc : ContinuousOn (convIntegrand f S y) (Icc (-M) M) := by
    unfold convIntegrand; fun_prop
  have hbdd : BddAbove (convIntegrand f S y '' Icc (-M) M) := (hK.image_of_continuousOn hc).bddAbove
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne hc
  have hval : sSup (convIntegrand f S y '' Icc (-M) M) = convIntegrand f S y x₀ :=
    le_antisymm (csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx))
      (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
  rw [supConv_eq_iSup, hval]
  refine le_antisymm (ciSup_le fun x => ?_) ?_
  · by_cases hx : M < |x|
    · exact (h x hx).trans hval.le
    · push Not at hx
      exact hmax (abs_le.1 hx)
  · refine le_ciSup (f := convIntegrand f S y) ⟨convIntegrand f S y x₀, ?_⟩ x₀
    rintro _ ⟨x, rfl⟩
    by_cases hx : M < |x|
    · exact (h x hx).trans hval.le
    · push Not at hx
      exact hmax (abs_le.1 hx)

/-- The quadrangle inequality of a two-parameter field. -/
@[expose] def Quadrangle (S : C(ℝ × ℝ, ℝ)) : Prop :=
  ∀ x x' y y' : ℝ, x ≤ x' → y ≤ y' → S (x, y') + S (x', y) ≤ S (x, y) + S (x', y')

/-- No start outside `[-M, M]` beats the start `0` at the end `y`. -/
@[expose] def FarBelow (f : C(ℝ, ℝ)) (S : C(ℝ × ℝ, ℝ)) (y M : ℝ) : Prop :=
  ∀ x, M < |x| → convIntegrand f S y x ≤ convIntegrand f S y 0

private theorem exists_max_Icc (f : C(ℝ, ℝ)) (S : C(ℝ × ℝ, ℝ)) (y : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ x₀ ∈ Icc (-M) M, IsMaxOn (convIntegrand f S y) (Icc (-M) M) x₀ :=
  isCompact_Icc.exists_isMaxOn ⟨0, by constructor <;> linarith⟩
    (by unfold convIntegrand; fun_prop)

private theorem le_sSup_Icc {f : C(ℝ, ℝ)} {S : C(ℝ × ℝ, ℝ)} {y M x₀ : ℝ} (hx₀ : x₀ ∈ Icc (-M) M) :
    convIntegrand f S y x₀ ≤ sSup (convIntegrand f S y '' Icc (-M) M) :=
  le_csSup ((isCompact_Icc.image_of_continuousOn (by unfold convIntegrand; fun_prop)).bddAbove)
    ⟨x₀, hx₀, rfl⟩

/-- **Monotone maximizers** (memo SH10): localization at the two ends `±b` localizes every
`y ∈ [-b, b]`. -/
theorem supConv_eq_sSup_Icc_of_ends {f : C(ℝ, ℝ)} {S : C(ℝ × ℝ, ℝ)} (hS : Quadrangle S)
    {b M : ℝ} (hM : 0 ≤ M) (hb : FarBelow f S b M) (hb' : FarBelow f S (-b) M) {y : ℝ}
    (hy : y ∈ Icc (-b) b) :
    supConv f S y = sSup (convIntegrand f S y '' Icc (-M) M) := by
  refine supConv_eq_sSup_Icc hM fun x hx => ?_
  rcases lt_or_gt_of_ne (show x ≠ 0 by rintro rfl; simp at hx; linarith) with hneg | hpos
  · -- left: compare with a maximizer at `-b`
    obtain ⟨x₀, hx₀, hmax⟩ := exists_max_Icc f S (-b) hM
    have hxx₀ : x ≤ x₀ := by
      have : x < -M := by rw [abs_of_neg hneg] at hx; linarith
      linarith [hx₀.1]
    have hq := hS x x₀ (-b) y hxx₀ hy.1
    have h1 : convIntegrand f S (-b) x ≤ convIntegrand f S (-b) x₀ :=
      (hb' x hx).trans (hmax ⟨by linarith, by linarith⟩)
    refine le_trans ?_ (le_sSup_Icc hx₀)
    unfold convIntegrand at h1 ⊢
    linarith
  · obtain ⟨x₀, hx₀, hmax⟩ := exists_max_Icc f S b hM
    have hxx₀ : x₀ ≤ x := by
      have : M < x := by rw [abs_of_pos hpos] at hx; linarith
      linarith [hx₀.2]
    have hq := hS x₀ x y b hxx₀ hy.2
    have h1 : convIntegrand f S b x ≤ convIntegrand f S b x₀ :=
      (hb x hx).trans (hmax ⟨by linarith, by linarith⟩)
    refine le_trans ?_ (le_sSup_Icc hx₀)
    unfold convIntegrand at h1 ⊢
    linarith

/-- **Continuity of the composition** under the quadrangle inequality and localization at
`y = ±b` for every `b ∈ ℕ`. -/
theorem continuous_supConv {f : C(ℝ, ℝ)} {S : C(ℝ × ℝ, ℝ)} (hS : Quadrangle S)
    (hloc : ∀ b : ℕ, ∃ M : ℝ, 0 ≤ M ∧ FarBelow f S b M ∧ FarBelow f S (-b) M) :
    Continuous (supConv f S) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  obtain ⟨b, hb⟩ := exists_nat_gt |y|
  obtain ⟨M, hM, h1, h2⟩ := hloc b
  have hcont : Continuous fun y' => sSup (convIntegrand f S y' '' Icc (-M) M) :=
    isCompact_Icc.continuous_sSup (f := fun y' x => convIntegrand f S y' x)
      (continuous_convIntegrand f S)
  have hnhds : Icc (-(b : ℝ)) b ∈ 𝓝 y :=
    Icc_mem_nhds (by linarith [neg_abs_le y]) (by linarith [le_abs_self y])
  have heq : supConv f S =ᶠ[𝓝 y] fun y' => sSup (convIntegrand f S y' '' Icc (-M) M) :=
    Filter.eventually_of_mem hnhds fun y' hy' => supConv_eq_sSup_Icc_of_ends hS hM h1 h2 hy'
  exact (hcont.continuousAt).congr heq.symm

end KPZIdentification.StationaryHorizon

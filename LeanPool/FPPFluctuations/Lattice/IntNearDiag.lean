/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanPool.FPPFluctuations.Lattice.IntNearDiag.Costs
import LeanPool.FPPFluctuations.Lattice.IntNearDiag.Interval

/-!
The one-sided linear estimate for the mean tilted cost near the zero diagonal
(intrinsic.tex, lines 520–528).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace FPPLattice

private theorem int_nearDiag_choose_test (v : ℝ) :
    ∃ b σ d : ℝ, b ∈ ({0, 1 / 2, -(1 / 2)} : Set ℝ) ∧
      (σ = 1 ∨ σ = -1) ∧ 0 < d ∧ σ * d + v = b := by
  by_cases hv : v ≤ 0
  · have hb : (1 / 2 : ℝ) ∈ ({0, 1 / 2, -(1 / 2)} : Set ℝ) :=
      mem_insert_of_mem _ (mem_insert _ _)
    exact ⟨1 / 2, 1, 1 / 2 - v, hb, Or.inl rfl, by linarith only [hv], by ring⟩
  · have hb : (-(1 / 2) : ℝ) ∈ ({0, 1 / 2, -(1 / 2)} : Set ℝ) :=
      mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))
    exact ⟨-(1 / 2), -1, v + 1 / 2, hb, Or.inr rfl, by linarith only [lt_of_not_ge hv], by ring⟩

private theorem int_nearDiag_order {σ s t : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 ≤ s)
    (hst : s ≤ t) :
    (0 ≤ σ * s ∧ σ * s ≤ σ * t) ∨ (σ * t ≤ σ * s ∧ σ * s ≤ 0) := by
  rcases hσ with rfl | rfl
  · exact Or.inl (by simpa only [one_mul] using And.intro hs hst)
  · exact Or.inr ⟨mul_le_mul_of_nonpos_left hst (by norm_num),
      mul_nonpos_of_nonpos_of_nonneg (by norm_num) hs⟩

private theorem int_nearDiag_step_from_test {μ : Measure intEpiSpace} {γ v σ d r : ℝ}
    (hs : ∀ᵐ E ∂μ, ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z)
    (hd : ∀ᵐ E ∂μ, ∀ x : ℝ, intEpiReach E x (x + v) (γ * v))
    (hm : ∀ᵐ E ∂μ, intEpiMonge E)
    (hσ : σ = 1 ∨ σ = -1) (hr : 0 ≤ r) (hrd : r ≤ d)
    (hf : ∀ᵐ E ∂μ, ∃ c : ℝ, intEpiCost E 0 (σ * d + v) = (c : EReal))
    (hi : Integrable (fun E => intTiltedCost γ E 0 (σ * d + v)) μ) :
    (∀ᵐ E ∂μ, ∃ c : ℝ, intEpiCost E 0 (σ * r + v) = (c : EReal)) ∧
      Integrable (fun E => intTiltedCost γ E 0 (σ * r + v)) μ := by
  have ha :
      ∀ᵐ E ∂μ, (∃ c : ℝ, intEpiCost E 0 (σ * r + v) = (c : EReal)) ∧
        0 ≤ intTiltedCost γ E 0 (σ * r + v) ∧
        intTiltedCost γ E 0 (σ * r + v) ≤ intTiltedCost γ E 0 (σ * d + v) := by
    filter_upwards [hs, hd, hm, hf] with E hE hD hM hF
    obtain ⟨hleft, hright, hsum⟩ :=
      int_tiltedCost_split hE hD hM (int_nearDiag_order hσ hr hrd) hF
    have hright_nonneg := int_tiltedCost_nonneg (hE (σ * r) (σ * d + v)) hright
    exact ⟨hleft, int_tiltedCost_nonneg (hE 0 _) hleft,
      (le_add_of_nonneg_right hright_nonneg).trans hsum⟩
  exact ⟨ha.mono fun _ h => h.1, hi.mono_nonneg
    (int_measurable_tiltedCost γ 0 (σ * r + v)).aestronglyMeasurable
    (ha.mono fun _ h => h.2.1) (ha.mono fun _ h => h.2.2)⟩

/-- A finite stationary cost on one side of the zero diagonal gives a linear mean bound. -/
theorem int_mean_near_zero_diagonal
    (L : ProbabilityMeasure intEpiSpace) (γ v : ℝ)
    (hsupport : ∀ᵐ E ∂(L : Measure intEpiSpace),
      ∀ x y z : ℝ, intEpiReach E x y z → γ * (y - x) ≤ z)
    (hdiag : ∀ᵐ E ∂(L : Measure intEpiSpace), ∀ x : ℝ,
      intEpiReach E x (x + v) (γ * v))
    (hmonge : ∀ᵐ E ∂(L : Measure intEpiSpace), intEpiMonge E)
    (hstat : ∀ d : ℝ, (L : Measure intEpiSpace).map (intTranslateEpi d) = L)
    (htest : ∀ y ∈ ({0, 1 / 2, -(1 / 2)} : Set ℝ),
      (∀ᵐ E ∂(L : Measure intEpiSpace), ∃ z : ℝ, intEpiCost E 0 y = (z : EReal)) ∧
      Integrable (fun E => (intEpiCost E 0 y).toReal) (L : Measure intEpiSpace)) :
    ∃ σ C r₀ : ℝ, |σ| = 1 ∧ 0 < C ∧ 0 < r₀ ∧
      ∀ x r : ℝ, 0 < r → r ≤ r₀ →
        let y := x + v + σ * r
        (∀ᵐ E ∂(L : Measure intEpiSpace), ∃ z : ℝ, intEpiCost E x y = (z : EReal)) ∧
        Integrable (fun E => (intEpiCost E x y).toReal) (L : Measure intEpiSpace) ∧
        (∫ E, (intEpiCost E x y).toReal - γ * (y - x) ∂(L : Measure intEpiSpace)) ≤ C * r := by
  let μ : Measure intEpiSpace := L
  obtain ⟨b, σ, d, hb, hσ, hd, hbd⟩ := int_nearDiag_choose_test v
  obtain ⟨hbf, hbi⟩ := htest b hb
  have hdf : ∀ᵐ E ∂μ, ∃ c : ℝ, intEpiCost E 0 (σ * d + v) = (c : EReal) := by
    rw [hbd]
    exact hbf
  have hdi : Integrable (fun E => intTiltedCost γ E 0 (σ * d + v)) μ := by
    rw [hbd]
    exact hbi.sub (integrable_const (γ * (b - 0)))
  have hstep (t : ℝ) (ht : 0 ≤ t) (htd : t ≤ d) :
      (∀ᵐ E ∂μ, ∃ c : ℝ, intEpiCost E 0 (σ * t + v) = (c : EReal)) ∧
        Integrable (fun E => intTiltedCost γ E 0 (σ * t + v)) μ :=
    int_nearDiag_step_from_test hsupport hdiag hmonge hσ ht htd hdf hdi
  let f : ℝ → ℝ := fun t => ∫ E, intTiltedCost γ E 0 (σ * t + v) ∂μ
  have hpos (t : ℝ) (ht : 0 ≤ t) (htd : t ≤ d) : 0 ≤ f t := by
    apply integral_nonneg_of_ae
    filter_upwards [hsupport, (hstep t ht htd).1] with E hE hf
    exact int_tiltedCost_nonneg (hE 0 _) hf
  have hsuper (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ d) :
      f s + f t ≤ f (s + t) := by
    have hsd := (le_add_of_nonneg_right ht : s ≤ s + t).trans hst
    have htd := (le_add_of_nonneg_left hs : t ≤ s + t).trans hst
    obtain ⟨_, his⟩ := hstep s hs hsd
    obtain ⟨_, hit⟩ := hstep t ht htd
    obtain ⟨hf, hist⟩ := hstep (s + t) (add_nonneg hs ht) hst
    have hy : (σ * t + v) + σ * s = σ * (s + t) + v := by ring
    have hit' : Integrable (fun E => intTiltedCost γ E (σ * s) (σ * (s + t) + v)) μ := by
      simpa only [zero_add, hy] using
        (int_integrable_tiltedCost_translate (hstat (σ * s)) γ 0 (σ * t + v)).mpr hit
    have him : (∫ E, intTiltedCost γ E (σ * s) (σ * (s + t) + v) ∂μ) = f t := by
      simpa only [zero_add, hy] using
        int_integral_tiltedCost_translate (hstat (σ * s)) γ 0 (σ * t + v)
    calc
      f s + f t = ∫ E, (intTiltedCost γ E 0 (σ * s + v) +
          intTiltedCost γ E (σ * s) (σ * (s + t) + v)) ∂μ := by
        rw [← him, ← integral_add his hit']
      _ ≤ f (s + t) := by
        apply integral_mono_ae (his.add hit') hist
        filter_upwards [hsupport, hdiag, hmonge, hf] with E hE hD hM hF
        exact (int_tiltedCost_split hE hD hM
          (int_nearDiag_order hσ hs (le_add_of_nonneg_right ht)) hF).2.2
  refine ⟨σ, max 1 (2 * f d / d), d / 2, ?_, ?_, by positivity, ?_⟩
  · rcases hσ with rfl | rfl <;> norm_num
  · exact zero_lt_one.trans_le (le_max_left _ _)
  · intro x r hr hrd
    have hrle : r ≤ d := hrd.trans (by linarith only [hd])
    obtain ⟨hrf, hri⟩ := hstep r hr.le hrle
    have hy : (σ * r + v) + x = x + v + σ * r := by ring
    have hf : ∀ᵐ E ∂μ, ∃ c : ℝ, intEpiCost E x (x + v + σ * r) = (c : EReal) := by
      simpa only [zero_add, hy] using
        (int_ae_epiCost_finite_translate (hstat x) 0 (σ * r + v)).mpr hrf
    have hi : Integrable (fun E => intTiltedCost γ E x (x + v + σ * r)) μ := by
      simpa only [zero_add, hy] using
        (int_integrable_tiltedCost_translate (hstat x) γ 0 (σ * r + v)).mpr hri
    have hi' : Integrable (fun E => (intEpiCost E x (x + v + σ * r)).toReal) μ := by
      have heq : (fun E => intTiltedCost γ E x (x + v + σ * r) +
          γ * (x + v + σ * r - x)) =
          fun E => (intEpiCost E x (x + v + σ * r)).toReal := by
        funext E
        exact sub_add_cancel _ _
      rw [← heq]
      exact hi.add (integrable_const _)
    have hmean : (∫ E, intTiltedCost γ E x (x + v + σ * r) ∂μ) = f r := by
      simpa only [zero_add, hy] using
        int_integral_tiltedCost_translate (hstat x) γ 0 (σ * r + v)
    refine ⟨hf, hi', ?_⟩
    change (∫ E, intTiltedCost γ E x (x + v + σ * r) ∂μ) ≤ _
    rw [hmean]
    exact (int_small_cost_of_superadditive_mean_on_interval f hpos hsuper hd hr hrd).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le)

end FPPLattice

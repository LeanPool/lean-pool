/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ActualCenteredForwardSpread
import all LeanPool.FermiWindowDepletion.C181Broader.Eq14PhysicalKernelExactHSEnergy
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Eq14 Native Physical Trial Cut -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace Pointwise

namespace C181Broader

/-- The actual full-plane spatial mask, staying on the same physical L²
space; there is no synthetic direct-sum norm or reweighting. -/
@[expose] def eq14PhysicalCut {d : ℕ} (S : Set (PhysicalSpace d)) (hS : MeasurableSet S)
    (u : PhysicalL2 d) : PhysicalL2 d :=
  (MemLp.indicator hS.nullMeasurableSet (Lp.memLp u)).toLp (S.indicator (⇑u))

theorem eq14PhysicalCut_rep {d : ℕ} (S : Set (PhysicalSpace d)) (hS : MeasurableSet S)
    (u : PhysicalL2 d) :
    ⇑(eq14PhysicalCut S hS u) =ᵐ[volume] S.indicator (⇑u) :=
  (MemLp.indicator hS.nullMeasurableSet (Lp.memLp u)).coeFn_toLp

/-- Exact mask/complement decomposition of each native trial wave. -/
theorem eq14PhysicalCut_add_compl {d : ℕ} (S : Set (PhysicalSpace d)) (hS : MeasurableSet S)
    (u : PhysicalL2 d) :
    eq14PhysicalCut S hS u + eq14PhysicalCut Sᶜ hS.compl u = u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (eq14PhysicalCut S hS u) (eq14PhysicalCut Sᶜ hS.compl u),
    eq14PhysicalCut_rep S hS u, eq14PhysicalCut_rep Sᶜ hS.compl u] with x h hx hx'
  rw [h, Pi.add_apply, hx, hx']
  by_cases hs : x ∈ S
  · rw [indicator_of_mem hs, indicator_of_notMem (show x ∉ Sᶜ from fun hn => hn hs), add_zero]
  · rw [indicator_of_notMem hs, indicator_of_mem (show x ∈ Sᶜ from hs), zero_add]

/-- Disjoint *physical* apertures make retained L² windows orthogonal.
The discarded pieces are not asserted orthogonal. -/
theorem eq14PhysicalCut_orthogonal_of_disjoint {d : ℕ} {S T : Set (PhysicalSpace d)}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hD : Disjoint S T) (u v : PhysicalL2 d) :
    inner ℂ (eq14PhysicalCut S hS u) (eq14PhysicalCut T hT v) = 0 := by
  rw [L2.inner_def]
  calc
    _ = ∫ _ : PhysicalSpace d, (0 : ℂ) := by
      apply integral_congr_ae
      filter_upwards [eq14PhysicalCut_rep S hS u, eq14PhysicalCut_rep T hT v] with x hx hy
      rw [hx, hy]
      by_cases ht : x ∈ T
      · have hs : x ∉ S := fun hs => Set.disjoint_left.1 hD hs ht
        rw [indicator_of_notMem hs, inner_zero_left]
      · rw [indicator_of_notMem ht, inner_zero_right]
    _ = _ := integral_zero _ _

/-- Masked original L² energy equals the true positive spatial integral,
with the same measure used for the native window estimates. -/
theorem eq14PhysicalCut_norm_sq_lintegral {d : ℕ} (S : Set (PhysicalSpace d)) (hS : MeasurableSet
  S)
    (u : PhysicalL2 d) :
    ENNReal.ofReal (‖eq14PhysicalCut S hS u‖^2) =
      ∫⁻ x in S, ENNReal.ofReal (‖u x‖^2) := by
  have hInt : Integrable (fun x => ‖u x‖^2) (volume : Measure (PhysicalSpace d)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt.integrableOn
    (Eventually.of_forall fun x => sq_nonneg ‖u x‖), eq14_norm_sq_L2]
  congr 1
  rw [← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [eq14PhysicalCut_rep S hS u] with x hx
  change ‖eq14PhysicalCut S hS u x‖^2 = S.indicator (fun x => ‖u x‖^2) x
  rw [hx]
  by_cases hs : x ∈ S
  · rw [indicator_of_mem hs, indicator_of_mem hs]
  · rw [indicator_of_notMem hs, indicator_of_notMem hs, norm_zero, zero_pow (by decide : 2 ≠ 0)]

/-- Actual physical complement mask removes an already retained disjoint
piece exactly. -/
theorem eq14PhysicalCut_cut_disjoint_zero {d : ℕ} {S T : Set (PhysicalSpace d)}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hD : Disjoint S T) (u : PhysicalL2 d) :
    eq14PhysicalCut S hS (eq14PhysicalCut T hT u) = 0 := by
  apply Lp.ext
  filter_upwards [eq14PhysicalCut_rep S hS (eq14PhysicalCut T hT u), eq14PhysicalCut_rep T hT u,
    Lp.coeFn_zero ℂ 2 (volume : Measure (PhysicalSpace d))] with x hx ht hz
  rw [hx]
  change ((0 : PhysicalL2 d) x) = 0 at hz
  rw [hz]
  by_cases hs : x ∈ S
  · have htn : x ∉ T := fun h => Set.disjoint_left.1 hD hs h
    rw [indicator_of_mem hs, ht, indicator_of_notMem htn]
  · rw [indicator_of_notMem hs]

end C181Broader

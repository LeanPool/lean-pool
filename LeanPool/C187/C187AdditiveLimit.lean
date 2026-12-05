/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! # Additivity under limits of interactions -/

open Filter MeasureTheory MeasureTheory.Measure Set Metric
open scoped Topology

public section

namespace C187

private theorem ae_locallyIntegrable_slices {w : ℝ × ℝ → ℝ}
    (hw : LocallyIntegrable w volume) :
    (∀ᵐ x ∂volume, LocallyIntegrable (fun y : ℝ ↦ w (x, y)) volume) ∧
      (∀ᵐ y ∂volume, LocallyIntegrable (fun x : ℝ ↦ w (x, y)) volume) := by
  let box (n : ℕ) := closedBall (0 : ℝ) (n : ℝ)
  have hcompact (n : ℕ) : IsCompact (box n) := isCompact_closedBall _ _
  have hbox (n : ℕ) : Integrable w
      (((volume : Measure ℝ).restrict (box n)).prod (volume.restrict (box n))) := by
    rw [Measure.prod_restrict]
    exact hw.integrableOn_isCompact ((hcompact n).prod (hcompact n))
  have hfirst (n : ℕ) : ∀ᵐ x ∂volume, x ∈ box n →
      IntegrableOn (fun y ↦ w (x, y)) (box n) volume :=
    (ae_restrict_iff' (hcompact n).measurableSet).mp (hbox n).prod_right_ae
  have hsecond (n : ℕ) : ∀ᵐ y ∂volume, y ∈ box n →
      IntegrableOn (fun x ↦ w (x, y)) (box n) volume :=
    (ae_restrict_iff' (hcompact n).measurableSet).mp (hbox n).prod_left_ae
  have hchoose {g : ℝ → ℝ} {x : ℝ} (hx : ∀ n : ℕ, x ∈ box n → IntegrableOn g (box n) volume) :
      LocallyIntegrable g volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨n, hn⟩ := exists_nat_ge (max r (dist x 0))
    exact (hx n (le_trans (le_max_right r (dist x 0)) hn)).mono_set
      (hr.trans (closedBall_subset_closedBall ((le_max_left r (dist x 0)).trans hn)))
  exact ⟨(eventually_countable_forall.mpr hfirst).mono (fun _ ↦ hchoose),
    (eventually_countable_forall.mpr hsecond).mono (fun _ ↦ hchoose)⟩

/-- The almost-everywhere limit of globally fixed-axis additive functions on
the plane has fixed-axis representatives. The basepoint is selected by Fubini. -/
theorem ae_eq_additive_of_ae_tendsto {w : ℝ × ℝ → ℝ} {u : ℕ → ℝ × ℝ → ℝ}
    (hu : ∀ n x y, u n (x, y) = u n (x, 0) + u n (0, y) - u n (0, 0))
    (hwloc : LocallyIntegrable w volume)
    (hw : ∀ᵐ z ∂volume, Tendsto (fun n ↦ u n z) atTop (𝓝 (w z))) :
    ∃ x₀ y₀ : ℝ, LocallyIntegrable (fun x ↦ w (x, y₀)) volume ∧
      LocallyIntegrable (fun y ↦ w (x₀, y)) volume ∧
      ∀ᵐ z ∂volume, w z = w (z.1, y₀) + w (x₀, z.2) - w (x₀, y₀) := by
  change ∀ᵐ z ∂(volume : Measure ℝ).prod volume, _ at hw
  obtain ⟨hfirst, hsecond⟩ := ae_locallyIntegrable_slices hwloc
  obtain ⟨x₀, hx₀, hlocx₀⟩ := ((ae_ae_of_ae_prod hw).and hfirst).exists
  have hreversed : ∀ᵐ z : ℝ × ℝ ∂(volume : Measure ℝ).prod volume,
      Tendsto (fun n ↦ u n (z.2, z.1)) atTop (𝓝 (w (z.2, z.1))) :=
    measurePreserving_swap.quasiMeasurePreserving.ae hw
  obtain ⟨y₀, hy₀, hbase, hlocy₀⟩ :=
    ((ae_ae_of_ae_prod hreversed).and (hx₀.and hsecond)).exists
  refine ⟨x₀, y₀, hlocy₀, hlocx₀, ?_⟩
  change ∀ᵐ z ∂(volume : Measure ℝ).prod volume, _
  have hleft := (quasiMeasurePreserving_fst
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae hy₀
  have hright := (quasiMeasurePreserving_snd
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae hx₀
  filter_upwards [hw, hleft, hright] with z hz hl hr
  have hrectangle (n : ℕ) :
      u n z = u n (z.1, y₀) + u n (x₀, z.2) - u n (x₀, y₀) := by
    have hxy := hu n z.1 z.2
    have hxy₀ := hu n z.1 y₀
    have hx₀y := hu n x₀ z.2
    have hx₀y₀ := hu n x₀ y₀
    linarith
  exact tendsto_nhds_unique hz (((hl.add hr).sub hbase).congr (fun n ↦ (hrectangle n).symm))

end C187

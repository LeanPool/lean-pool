/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.Analysis.Real.Cardinality
public import LeanPool.KPZDirectedLandscape.Brownian.Tilt.Clipped
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Inputs

import LeanPool.KPZDirectedLandscape.Identification.DZ.Tilt.CameronMartin
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Topology.Order.Compact

/-!
# Brownian motion plus a fixed function has no tied maxima over disjoint intervals

For a continuous `h` and `b < c`, a Brownian path `f` almost surely has
`max_{[a, b]} (f + h) ≠ max_{[c, d]} (f + h)` (`brownianLaw_tieSet`). This is the one-time input
to the uniqueness of geodesics (Dauvergne–Ortmann–Virág, arXiv:1812.00309v7, Lemma 9.5).

Proof by quasi-invariance. Let `D(f)` be the difference of the two maxima. Adding `m` times the
ramp that is constant before `b` and after `c` changes `D` by `m (c - b)`, and by Cameron–Martin
the law of the shifted path is absolutely continuous. Only countably many levels of `D` have
positive probability, so some level is null, and the shift carries it to the level `0`.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace KPZIdentification.Geodesics

open KPZDirectedLandscape.Brownian KPZIdentification.DZ

/-- The paths `f` for which `f + h` has the same maximum over `[a, b]` and over `[c, d]`. -/
@[expose] def tieSet (h : C(ℝ, ℝ)) (a b c d : ℝ) : Set C(ℝ, ℝ) :=
  {f | sSup ((fun z => f z + h z) '' Icc a b) = sSup ((fun z => f z + h z) '' Icc c d)}

private theorem continuous_sSup_add (a b : ℝ) :
    Continuous fun p : C(ℝ, ℝ) × C(ℝ, ℝ) => sSup ((fun z => p.2 z + p.1 z) '' Icc a b) :=
  isCompact_Icc.continuous_sSup (f := fun (p : C(ℝ, ℝ) × C(ℝ, ℝ)) z => p.2 z + p.1 z)
    (by fun_prop)

/-- The tie event is closed jointly in the function and the path. -/
theorem isClosed_tieSet_prod (a b c d : ℝ) :
    IsClosed {p : C(ℝ, ℝ) × C(ℝ, ℝ) | p.2 ∈ tieSet p.1 a b c d} :=
  isClosed_eq (continuous_sSup_add a b) (continuous_sSup_add c d)

theorem measurableSet_tieSet (h : C(ℝ, ℝ)) (a b c d : ℝ) : MeasurableSet (tieSet h a b c d) :=
  ((isClosed_tieSet_prod a b c d).preimage (Continuous.prodMk_right h)).measurableSet

/-- The maximum over a nonempty interval of a function shifted by a constant there. -/
private theorem sSup_image_add_const {F G : ℝ → ℝ} {a b κ : ℝ} (hab : a ≤ b) (hF : Continuous F)
    (hG : ∀ z ∈ Icc a b, G z = F z + κ) :
    sSup (G '' Icc a b) = sSup (F '' Icc a b) + κ := by
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hF.continuousOn
  have h1 : IsGreatest (F '' Icc a b) (F z) :=
    ⟨mem_image_of_mem _ hz, by rintro _ ⟨w, hw, rfl⟩; exact hmax hw⟩
  have h2 : IsGreatest (G '' Icc a b) (F z + κ) :=
    ⟨⟨z, hz, hG z hz⟩, by
      rintro _ ⟨w, hw, rfl⟩
      rw [hG w hw]
      exact add_le_add_left (hmax hw) κ⟩
  rw [h1.csSup_eq, h2.csSup_eq]

/-- Ties depend only on the increments of the path over a window containing both intervals. -/
theorem mem_tieSet_congr {h f g : C(ℝ, ℝ)} {a b c d κ : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hfg : ∀ z ∈ Icc a d, g z = f z + κ) :
    g ∈ tieSet h a b c d ↔ f ∈ tieSet h a b c d := by
  have h1 := sSup_image_add_const (F := fun z => f z + h z) (G := fun z => g z + h z) (κ := κ)
    hab (by fun_prop) fun z hz => by rw [hfg z ⟨hz.1, hz.2.trans (hbc.trans hcd)⟩]; ring
  have h2 := sSup_image_add_const (F := fun z => f z + h z) (G := fun z => g z + h z) (κ := κ)
    hcd (by fun_prop) fun z hz => by rw [hfg z ⟨(hab.trans hbc).trans hz.1, hz.2⟩]; ring
  change _ = _ ↔ _ = _
  rw [h1, h2, add_left_inj]

/-- Add `m` times a ramp, constant before `b` and after `c`. -/
private noncomputable def addRamp (m b c : ℝ) (f : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  addClippedDrifts c.toNNReal 0 m (addClippedDrifts b.toNNReal 0 (-m)
    (addClippedDrifts (-b).toNNReal (-m) 0 (addClippedDrifts (-c).toNNReal m 0 f)))

private theorem addRamp_apply (m b c : ℝ) (f : C(ℝ, ℝ)) (z : ℝ) :
    addRamp m b c f z = f z + m * (min (max (-c) 0) (max 0 (-z)) - min (max (-b) 0) (max 0 (-z)) +
      (min (max c 0) (max 0 z) - min (max b 0) (max 0 z))) := by
  change f z + (m * min ((-c).toNNReal : ℝ) (max 0 (-z)) +
      0 * min ((-c).toNNReal : ℝ) (max 0 z)) +
    (-m * min ((-b).toNNReal : ℝ) (max 0 (-z)) + 0 * min ((-b).toNNReal : ℝ) (max 0 z)) +
    (0 * min (b.toNNReal : ℝ) (max 0 (-z)) + -m * min (b.toNNReal : ℝ) (max 0 z)) +
    (0 * min (c.toNNReal : ℝ) (max 0 (-z)) + m * min (c.toNNReal : ℝ) (max 0 z)) = _
  simp only [Real.coe_toNNReal']
  ring

private theorem addRamp_of_le {b c z : ℝ} (m : ℝ) (hbc : b ≤ c) (hz : z ≤ b) (f : C(ℝ, ℝ)) :
    addRamp m b c f z = f z + m * (max (-c) 0 - max (-b) 0) := by
  rw [addRamp_apply, min_eq_left (b := max 0 (-z)), min_eq_left (b := max 0 (-z)),
    min_eq_right (a := max c 0), min_eq_right (a := max b 0), sub_self, add_zero]
  · rw [max_comm]; exact max_le_max hz le_rfl
  · rw [max_comm]; exact max_le_max (hz.trans hbc) le_rfl
  · rw [max_comm 0]; exact max_le_max (by linarith) le_rfl
  · rw [max_comm 0]; exact max_le_max (by linarith) le_rfl

private theorem addRamp_of_ge {b c z : ℝ} (m : ℝ) (hbc : b ≤ c) (hz : c ≤ z) (f : C(ℝ, ℝ)) :
    addRamp m b c f z = f z + m * (max c 0 - max b 0) := by
  rw [addRamp_apply, min_eq_right (b := max 0 (-z)), min_eq_right (b := max 0 (-z)),
    min_eq_left (a := max c 0), min_eq_left (a := max b 0), sub_self, zero_add]
  · rw [max_comm 0]; exact max_le_max (hbc.trans hz) le_rfl
  · rw [max_comm 0]; exact max_le_max hz le_rfl
  · rw [max_comm]; exact max_le_max (by linarith) le_rfl
  · rw [max_comm]; exact max_le_max (by linarith) le_rfl

private theorem map_comp_ac {ν : Measure C(ℝ, ℝ)} {g h : C(ℝ, ℝ) → C(ℝ, ℝ)}
    (hg : Measurable g) (hh : Measurable h) (h1 : ν.map g ≪ ν) (h2 : ν.map h ≪ ν) :
    ν.map (h ∘ g) ≪ ν := by
  rw [← Measure.map_map hh hg]
  exact (h1.map hh).trans h2

private theorem measurable_addRamp (m b c : ℝ) : Measurable (addRamp m b c) :=
  (measurable_addClippedDrifts _ _ _).comp ((measurable_addClippedDrifts _ _ _).comp
    ((measurable_addClippedDrifts _ _ _).comp (measurable_addClippedDrifts _ _ _)))

private theorem map_addRamp_ac (σ m b c : ℝ) :
    (brownianLaw 2 σ : Measure C(ℝ, ℝ)).map (addRamp m b c) ≪
      (brownianLaw 2 σ : Measure C(ℝ, ℝ)) := by
  have hac := Tilt.brownianLaw_map_addClippedDrifts_ac σ
  have hm := measurable_addClippedDrifts
  have h2 := map_comp_ac (hm _ _ _) (hm _ _ _) (hac (-c).toNNReal m 0) (hac (-b).toNNReal (-m) 0)
  have h3 := map_comp_ac ((hm _ _ _).comp (hm _ _ _)) (hm _ _ _) h2 (hac b.toNNReal 0 (-m))
  exact map_comp_ac ((hm _ _ _).comp ((hm _ _ _).comp (hm _ _ _))) (hm _ _ _) h3
    (hac c.toNNReal 0 m)

/-- **No ties for Brownian motion plus a fixed function.** -/
theorem brownianLaw_tieSet (σ : ℝ) (h : C(ℝ, ℝ)) {a b c d : ℝ} (hab : a ≤ b) (hbc : b < c)
    (hcd : c ≤ d) : (brownianLaw 2 σ : Measure C(ℝ, ℝ)) (tieSet h a b c d) = 0 := by
  let D : C(ℝ, ℝ) → ℝ := fun f =>
    sSup ((fun z => f z + h z) '' Icc c d) - sSup ((fun z => f z + h z) '' Icc a b)
  have hD : Measurable D :=
    (((continuous_sSup_add c d).sub (continuous_sSup_add a b)).comp
      (Continuous.prodMk_right h)).measurable
  -- The ramp shifts `D` by `m (c - b)`.
  have hshift : ∀ (m : ℝ) (f : C(ℝ, ℝ)), D (addRamp m b c f) = D f + m * (c - b) := by
    intro m f
    have h1 := sSup_image_add_const (F := fun z => f z + h z)
      (G := fun z => addRamp m b c f z + h z) hab (by fun_prop)
      fun z hz => by rw [addRamp_of_le m hbc.le hz.2, add_right_comm]
    have h2 := sSup_image_add_const (F := fun z => f z + h z)
      (G := fun z => addRamp m b c f z + h z) hcd (by fun_prop)
      fun z hz => by rw [addRamp_of_ge m hbc.le hz.1, add_right_comm]
    have h3 : max c 0 - max (-c) 0 = c := max_zero_sub_eq_self c
    have h4 : max b 0 - max (-b) 0 = b := max_zero_sub_eq_self b
    simp only [D]
    rw [h1, h2]
    linear_combination m * (h3 - h4)
  -- Some level of `D` is null.
  have hcount : Set.Countable {r : ℝ | 0 < (brownianLaw 2 σ : Measure C(ℝ, ℝ)) {f | D f = r}} :=
    Measure.countable_meas_level_set_pos hD
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (brownianLaw 2 σ : Measure C(ℝ, ℝ)) {f | D f = r} = 0 := by
    by_contra hcon
    push Not at hcon
    refine not_countable_univ (α := ℝ) (hcount.mono fun r _ => ?_)
    exact pos_iff_ne_zero.2 (hcon r)
  have hcb : c - b ≠ 0 := (sub_pos.2 hbc).ne'
  have hpre : (brownianLaw 2 σ : Measure C(ℝ, ℝ)).map (addRamp (r / (c - b)) b c)
      (D ⁻¹' {r}) = 0 := map_addRamp_ac σ (r / (c - b)) b c hr
  rw [Measure.map_apply (measurable_addRamp _ _ _) (hD (measurableSet_singleton r))] at hpre
  convert hpre using 2
  ext f
  change _ = _ ↔ D (addRamp (r / (c - b)) b c f) = r
  rw [hshift, div_mul_cancel₀ _ hcb, add_eq_right, sub_eq_zero]
  exact eq_comm

end KPZIdentification.Geodesics

end

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Assembly.Horizon
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Tilt.Profile
public import LeanPool.KPZDirectedLandscape.Brownian.Tilt.Clipped

import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Symmetry

/-!
# Cameron–Martin for the localizing tilt

DZ (arXiv:2412.13032, §3.4): shifting the Brownian inputs `B` of the stationary horizon by the
deterministic profiles `φ_j` (`Profile.lean`) gives a law absolutely continuous with respect to
the law of `B` ("by the Cameron–Martin theorem"). Here the shift is realized as three successive
clipped drift tilts (`addClippedDrifts`, whose law is an explicit density times Wiener measure,
`map_addClippedDrifts_eq_withDensity`), so absolute continuity follows without a general
Cameron–Martin theorem.

* `tiltPath_apply`: the tilted path is `B_j + φ_j`;
* `brownianLaw_map_tiltPath_ac`: one tilted Brownian motion is absolutely continuous;
* `brownianFamilyLaw_map_tiltFamily_ac`: so is the tilted independent family.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace KPZIdentification.DZ.Tilt

open KPZDirectedLandscape.Brownian KPZIdentification.DZ

/-- The tilted path `B + φ_j`, as three clipped drift tilts. -/
@[expose] noncomputable def tiltPath (T : ℝ≥0) (S N x j : ℝ) (f : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  addClippedDrifts T (-(j * S) - N) (j * S - N)
    (addClippedDrifts x.toNNReal 0 (2 * N) (addClippedDrifts (-x).toNNReal (2 * N) 0 f))

theorem measurable_tiltPath (T : ℝ≥0) (S N x j : ℝ) : Measurable (tiltPath T S N x j) :=
  (measurable_addClippedDrifts _ _ _).comp
    ((measurable_addClippedDrifts _ _ _).comp (measurable_addClippedDrifts _ _ _))

private theorem abs_sub_abs_eq {x m : ℝ} (hm : 0 ≤ m) :
    |x| - |m - x| = 2 * min (max x 0) m - m := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, abs_of_nonneg hx]
    rcases le_total m x with hmx | hmx
    · rw [min_eq_right hmx, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_left hmx, abs_of_nonneg (by linarith)]; ring
  · rw [max_eq_right hx, min_eq_left hm, abs_of_nonpos hx, abs_of_nonneg (by linarith)]; ring

private theorem tilt_identity {T x : ℝ} (hT : 0 ≤ T) (hx : |x| ≤ T) (S N j t : ℝ) :
    2 * N * min (max (-x) 0) (max 0 (-t)) + 0 * min (max (-x) 0) (max 0 t) +
      (0 * min (max x 0) (max 0 (-t)) + 2 * N * min (max x 0) (max 0 t)) +
      ((-(j * S) - N) * min T (max 0 (-t)) + (j * S - N) * min T (max 0 t)) =
      j * S * clipT T t + N * (|x| - |clipT T t - x|) := by
  have hxp : max x 0 ≤ T := max_le (le_abs_self x |>.trans hx) hT
  have hxm : max (-x) 0 ≤ T := max_le (neg_le_abs x |>.trans hx) hT
  rcases le_total 0 t with ht | ht
  · have hc : clipT T t = min t T := by
      unfold clipT; rw [max_eq_right (by linarith [le_min ht hT])]
    rw [max_eq_left (by linarith : -t ≤ 0), max_eq_right ht, min_eq_right (le_max_right (-x) 0),
      min_eq_right (le_max_right x 0), min_eq_right hT, hc, abs_sub_abs_eq (le_min ht hT),
      min_comm T t]
    have : min (max x 0) t = min (max x 0) (min t T) := by
      rw [← min_assoc, min_comm (max x 0) t, min_assoc, min_eq_left hxp]
    rw [this]; ring
  · have hc : clipT T t = -min (-t) T := by
      have h1 : max (-T) t = -min T (-t) := by rw [← max_neg_neg, neg_neg]
      unfold clipT; rw [min_eq_left (by linarith : t ≤ T), h1, min_comm]
    have hm : 0 ≤ min (-t) T := le_min (by linarith) hT
    have habs : |x| - |-min (-t) T - x| = 2 * min (max (-x) 0) (min (-t) T) - min (-t) T := by
      have h2 := abs_sub_abs_eq (x := -x) hm
      rwa [abs_neg, show min (-t) T - -x = -(-min (-t) T - x) by ring, abs_neg] at h2
    rw [max_eq_left ht, max_eq_right (by linarith : 0 ≤ -t), min_eq_right (le_max_right (-x) 0),
      min_eq_right (le_max_right x 0), min_eq_right hT, hc, habs, min_comm T (-t)]
    have : min (max (-x) 0) (-t) = min (max (-x) 0) (min (-t) T) := by
      rw [← min_assoc, min_comm (max (-x) 0) (-t), min_assoc, min_eq_left hxm]
    rw [this]; ring

/-- The tilted path is `B + φ_j`. -/
theorem tiltPath_apply {T : ℝ≥0} {x : ℝ} (hx : |x| ≤ T) (S N j : ℝ) (f : C(ℝ, ℝ)) (t : ℝ) :
    tiltPath T S N x j f t = f t + tiltProfile T S N x j t := by
  change f t + (2 * N * min ((-x).toNNReal : ℝ) (max 0 (-t)) +
      0 * min ((-x).toNNReal : ℝ) (max 0 t)) +
    (0 * min (x.toNNReal : ℝ) (max 0 (-t)) + 2 * N * min (x.toNNReal : ℝ) (max 0 t)) +
    ((-(j * S) - N) * min (T : ℝ) (max 0 (-t)) + (j * S - N) * min (T : ℝ) (max 0 t)) = _
  rw [Real.coe_toNNReal', Real.coe_toNNReal', tiltProfile_apply,
    ← tilt_identity T.coe_nonneg hx S N j t]
  ring

/-- Brownian motion with drift `m` is a drift image of the centered Wiener law. -/
theorem brownianLaw_eq_map_addDrift (m : ℝ) :
    (brownianLaw 2 m : Measure C(ℝ, ℝ)) =
      (brownianLaw 2 0 : Measure C(ℝ, ℝ)).map (addDrift m) := by
  have h := eq_brownianLaw_of_is_two_sided_brownian
    (is_two_sided_brownian_map_addDrift (is_two_sided_brownian_brownianLaw 2 0) m)
  rw [zero_add] at h
  rw [← h, ProbabilityMeasure.toMeasure_map]

/-- One clipped drift tilt of Brownian motion with drift is absolutely continuous. -/
theorem brownianLaw_map_addClippedDrifts_ac (m : ℝ) (R : ℝ≥0) (mL mR : ℝ) :
    (brownianLaw 2 m : Measure C(ℝ, ℝ)).map (addClippedDrifts R mL mR) ≪
      (brownianLaw 2 m : Measure C(ℝ, ℝ)) := by
  have hW : is_two_sided_wiener₂ (brownianLaw 2 0) := is_two_sided_brownian_brownianLaw 2 0
  have hcomm : addClippedDrifts R mL mR ∘ addDrift m = addDrift m ∘ addClippedDrifts R mL mR := by
    funext f; ext t
    change f t + m * t + _ = f t + _ + m * t
    ring
  rw [brownianLaw_eq_map_addDrift m,
    Measure.map_map (measurable_addClippedDrifts _ _ _) (measurable_addDrift m), hcomm,
    ← Measure.map_map (measurable_addDrift m) (measurable_addClippedDrifts _ _ _),
    map_addClippedDrifts_eq_withDensity hW]
  exact (withDensity_absolutelyContinuous _ _).map (measurable_addDrift m)

private theorem map_comp_ac {α : Type*} [MeasurableSpace α] {ν : Measure α} {g h : α → α}
    (hg : Measurable g) (hh : Measurable h) (h1 : ν.map g ≪ ν) (h2 : ν.map h ≪ ν) :
    ν.map (h ∘ g) ≪ ν := by
  rw [← Measure.map_map hh hg]
  exact (h1.map hh).trans h2

/-- **Cameron–Martin for the tilt** (DZ §3.4): the tilted Brownian motion is absolutely
continuous with respect to Brownian motion. -/
theorem brownianLaw_map_tiltPath_ac (m : ℝ) (T : ℝ≥0) (S N x j : ℝ) :
    (brownianLaw 2 m : Measure C(ℝ, ℝ)).map (tiltPath T S N x j) ≪
      (brownianLaw 2 m : Measure C(ℝ, ℝ)) := by
  have h12 := map_comp_ac (measurable_addClippedDrifts _ _ _) (measurable_addClippedDrifts _ _ _)
    (brownianLaw_map_addClippedDrifts_ac m (-x).toNNReal (2 * N) 0)
    (brownianLaw_map_addClippedDrifts_ac m x.toNNReal 0 (2 * N))
  exact map_comp_ac ((measurable_addClippedDrifts _ _ _).comp (measurable_addClippedDrifts _ _ _))
    (measurable_addClippedDrifts _ _ _) h12 (brownianLaw_map_addClippedDrifts_ac m T _ _)

/-- Products of absolutely continuous laws are absolutely continuous. -/
theorem pi_absolutelyContinuous {α : Type*} [MeasurableSpace α] :
    ∀ {k : ℕ} (ρ ν : Fin k → Measure α) [∀ i, SigmaFinite (ρ i)] [∀ i, SigmaFinite (ν i)],
      (∀ i, ρ i ≪ ν i) → Measure.pi ρ ≪ Measure.pi ν
  | 0, ρ, ν, _, _, _ => by rw [Measure.pi_of_empty ρ, Measure.pi_of_empty ν]
  | k + 1, ρ, ν, _, _, h => by
    have eρ := MeasurePreserving.symm _ (measurePreserving_piFinSuccAbove ρ 0)
    have eν := MeasurePreserving.symm _ (measurePreserving_piFinSuccAbove ν 0)
    rw [← eρ.map_eq, ← eν.map_eq]
    exact ((h 0).prod (pi_absolutelyContinuous _ _ fun i => h _)).map eρ.measurable

/-- The tilted family `(B_j + φ_j)_j`. -/
@[expose] noncomputable def tiltFamily {k : ℕ} (T : ℝ≥0) (S N : ℝ) (x : Fin k → ℝ)
    (B : Fin k → C(ℝ, ℝ)) : Fin k → C(ℝ, ℝ) :=
  fun i => tiltPath T S N (x i) ((i : ℕ) : ℝ) (B i)

theorem measurable_tiltFamily {k : ℕ} (T : ℝ≥0) (S N : ℝ) (x : Fin k → ℝ) :
    Measurable (tiltFamily T S N x) :=
  measurable_pi_iff.2 fun i => (measurable_tiltPath _ _ _ _ _).comp (measurable_pi_apply i)

/-- **Cameron–Martin for the tilted family** (DZ §3.4). -/
theorem brownianFamilyLaw_map_tiltFamily_ac {k : ℕ} (a : Fin k → ℝ) (T : ℝ≥0) (S N : ℝ)
    (x : Fin k → ℝ) : (brownianFamilyLaw a).map (tiltFamily T S N x) ≪ brownianFamilyLaw a := by
  have : ∀ i : Fin k, IsProbabilityMeasure ((brownianLaw 2 (a i) : Measure C(ℝ, ℝ)).map
      (tiltPath T S N (x i) ((i : ℕ) : ℝ))) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (measurable_tiltPath _ _ _ _ _).aemeasurable).2
      inferInstance
  unfold brownianFamilyLaw
  change (Measure.pi fun i => (brownianLaw 2 (a i) : Measure C(ℝ, ℝ))).map
      (fun B i => tiltPath T S N (x i) ((i : ℕ) : ℝ) (B i)) ≪ _
  rw [Measure.pi_map_pi (fun i => (measurable_tiltPath _ _ _ _ _).aemeasurable)]
  exact pi_absolutelyContinuous _ _ fun i => brownianLaw_map_tiltPath_ac _ _ _ _ _ _

end KPZIdentification.DZ.Tilt

end

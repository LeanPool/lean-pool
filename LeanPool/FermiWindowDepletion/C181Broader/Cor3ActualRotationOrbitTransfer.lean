/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualFiniteRotations
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualPressureMonotone
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualQuotaDomains
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Positivity

/-! # Transfer from literal rotational orbit averages to original pressure
The independently produced mean-width geometry is a separate premise.
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Pointwise Topology
namespace C181Broader

/-- Exact minimal outer-approximation interface for the rotational
average. The width-ball geometry supplies this; it is not presupposed
in the original pressure or experiment. -/
def Cor3HasOrbitOuterApprox {d : ℕ} (A B : Set (PhysicalSpace d)) : Prop :=
  ∀ ε > (0 : ℝ), ∃ L : List (ℝ × (PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d)),
    (∀ q ∈ L, 0 < q.1) ∧ (L.map Prod.fst).sum = 1 ∧
    cor3WeightedRotationSum A L ⊆ (1 + ε) • B

/-- The true pressure under any compact convex orbit outer limit
dominates the original pressure for the same fixed spherical sea and
negative field. Only containment in shrinking dilates is needed. -/
theorem cor3_actual_pressure_le_of_orbit_outer_approx {d : ℕ} (hd : 0 < d)
    (A B : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (hB : IsCompact B) (cB : Convex ℝ B)
    (iB : (interior B).Nonempty) (app : Cor3HasOrbitOuterApprox A B)
    {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    cor3ActualPressure A (Metric.closedBall 0 r) u ≤
      cor3ActualPressure B (Metric.closedBall 0 r) u := by
  let F : Set (PhysicalSpace d) := Metric.closedBall 0 r
  have Fc : IsCompact F := isCompact_closedBall _ _
  have Fv : Convex ℝ F := convex_closedBall _ _
  have Fi : (interior F).Nonempty :=
    ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self
      hr)⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, Ppos, _, _⟩ :=
    cor3_actual_pressure_and_depletion_dual hd A F hA Fc cA Fv iA Fi
  have comparison (ε : ℝ) (he : 0 < ε) :
      cor3ActualPressure A F u ≤ (1 + ε)^(d + 1) * cor3ActualPressure B F u := by
    obtain ⟨L, pos, mass, hsub⟩ := app ε he
    have hnil : L ≠ [] := by
      intro e
      rw [e] at mass
      norm_num at mass
    obtain ⟨_, hc, cv, ci, root⟩ :=
      cor3_actual_weighted_rotations_pressure hd A hA cA iA hr hu L pos hnil
    rw [mass, one_mul, one_mul] at root
    let C := cor3WeightedRotationSum A L
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, Cpos, _, _⟩ :=
      cor3_actual_pressure_and_depletion_dual hd C F hc Fc cv Fv ci Fi
    have one : cor3ActualPressure A F u ≤ cor3ActualPressure C F u :=
      (Real.rpow_le_rpow_iff (Ppos u hu).le (Cpos u hu).le (by positivity)).mp root
    have hp : 0 < 1 + ε := by positivity
    have two := cor3_actual_pressure_mono_aperture hd C ((1 + ε) • B) F hc cv ci
      (hB.smul _) (cB.smul _) Fc Fv Fi hsub hu
    have hnorm : 0 ≤ u / (1 + ε) := div_nonneg hu.le hp.le
    have hscale := (eq22_actual_canonical_pressure_scale hd B F hB cB iB Fc Fv Fi hp hnorm).2
    rw [mul_comm (1 + ε), div_mul_cancel₀ _ hp.ne'] at hscale
    have three := cor3_actual_pressure_mono_field hd B F hB cB iB Fc Fv Fi hnorm
      (div_le_self hu.le (le_add_of_nonneg_right he.le))
    rw [hscale] at two
    exact one.trans (two.trans (mul_le_mul_of_nonneg_left three (pow_nonneg hp.le _)))
  have hh : Continuous (fun ε : ℝ ↦ (1 + ε)^(d + 1) * cor3ActualPressure B F u) :=
    (((continuous_const : Continuous (fun _ : ℝ ↦ (1 : ℝ))).add continuous_id).pow (d +
      1)).mul_const _
  have hL := hh.continuousAt (x := (0 : ℝ))
  change Tendsto _ (𝓝 (0 : ℝ)) (𝓝 ((1 + (0 : ℝ))^(d + 1) * cor3ActualPressure B F u)) at hL
  rw [add_zero, one_pow, one_mul] at hL
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (hL.mono_left nhdsWithin_le_nhds)
    (hpos.mono comparison)

/-- The pressure advantage of one actual, fixed, nonhomothetic first
pair persists through approximation of the width ball. The averaging
sequence never needs a uniform lower bound on its new individual gaps. -/
theorem cor3_actual_pressure_lt_of_first_rotation_orbit_outer_approx {d : ℕ} (hd : 0 < d)
    (A B : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (hB : IsCompact B) (cB : Convex ℝ B)
    (iB : (interior B).Nonempty) (Q : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d)
    (hn : ¬ ∃ (t : PhysicalSpace d) (b : ℝ), 0 < b ∧ Q '' A = (fun x => b • x + t) '' A)
    (app : Cor3HasOrbitOuterApprox ((1 / 2 : ℝ) • (A + Q '' A)) B)
    {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    cor3ActualPressure A (Metric.closedBall 0 r) u <
      cor3ActualPressure B (Metric.closedBall 0 r) u := by
  obtain ⟨Qc, Qv, Qi⟩ := cor3_actual_weighted_rotation_geometry A hA cA iA Q (w:=1) one_pos
  rw [one_smul] at Qc Qv Qi
  have iC : (interior ((1 / 2 : ℝ) • (A + Q '' A))).Nonempty := by
    rw [interior_smul₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    exact (cor3_actual_minkowski_interior iA Qi).image _
  exact (cor3_actual_strict_first_rotation_pressure hd A hA cA iA Q hr hu hn).trans_le
    (cor3_actual_pressure_le_of_orbit_outer_approx hd _ B ((hA.add Qc).smul _)
      ((cA.add Qv).smul _) iC hB cB iB app hr hu)

/-- At the common absolute quota, including the zero quota, the fixed
first-pair strictness of the exact pressure implies strict original
depletion against its orbit outer limit. No new probability law or
pressure derivative comparison is needed. -/
theorem cor3_actual_depletion_lt_of_first_rotation_orbit_outer_approx {d : ℕ} (hd : 0 < d)
    (A B : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (hB : IsCompact B) (cB : Convex ℝ B)
    (iB : (interior B).Nonempty) (Q : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d)
    (hn : ¬ ∃ (t : PhysicalSpace d) (b : ℝ), 0 < b ∧ Q '' A = (fun x => b • x + t) '' A)
    (app : Cor3HasOrbitOuterApprox ((1 / 2 : ℝ) • (A + Q '' A)) B)
    {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x)
    (hxν : x < volume.real A * volume.real (Metric.closedBall (0 : PhysicalSpace d) r) / (2 *
      Real.pi) ^ d) :
    cor3ActualDepletionRate A (Metric.closedBall 0 r) x <
      cor3ActualDepletionRate B (Metric.closedBall 0 r) x := by
  let F : Set (PhysicalSpace d) := Metric.closedBall 0 r
  have Fc : IsCompact F := isCompact_closedBall _ _
  have Fv : Convex ℝ F := convex_closedBall _ _
  have Fi : (interior F).Nonempty :=
    ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self
      hr)⟩
  obtain ⟨u, hu, hU⟩ := cor3_actual_positive_depletion_field hd A F hA cA iA Fc Fv Fi hx hxν
  obtain ⟨_, h, _, _, _, _, _, _, _, _, _, _, _, hD, _⟩ :=
    cor3_actual_pressure_and_depletion_dual hd B F hB Fc cB Fv iB Fi
  have hS : cor3ActualDepletionRate B F x = eq15NativeDepletionRate h x :=
    (hD x hx).csSup_eq ⟨cor3ActualPressure B F u-u * x, u, hu.le, rfl⟩
  calc
    cor3ActualDepletionRate A F x = cor3ActualPressure A F u-u * x := hU
    _ < cor3ActualPressure B F u-u * x := sub_lt_sub_right
      (cor3_actual_pressure_lt_of_first_rotation_orbit_outer_approx hd A B hA cA iA hB cB iB Q hn
        app hr hu) _
    _ ≤ cor3ActualDepletionRate B F x := hS.symm ▸ (hD x hx).1 ⟨u, hu.le, rfl⟩

/-- The canonical spherical-sea orbit continuation preserves the absolute
quota on both sides. Weak pressure improvement gives weak depletion
improvement; a strictly subtypical quota remains below the target mean. -/
theorem cor3_actual_depletion_and_quota_of_orbit_outer_approx {d : ℕ} (hd : 0 < d)
    (A B : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (hB : IsCompact B) (cB : Convex ℝ B)
    (iB : (interior B).Nonempty) (app : Cor3HasOrbitOuterApprox A B)
    {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x)
    (hxν : x < volume.real A * volume.real (Metric.closedBall (0 : PhysicalSpace d) r) / (2 *
      Real.pi) ^ d) :
    cor3ActualDepletionRate A (Metric.closedBall 0 r) x ≤
      cor3ActualDepletionRate B (Metric.closedBall 0 r) x ∧
    x < volume.real B * volume.real (Metric.closedBall (0 : PhysicalSpace d) r) / (2 * Real.pi)^d
      := by
  let F : Set (PhysicalSpace d) := Metric.closedBall 0 r
  have Fc : IsCompact F := isCompact_closedBall _ _
  have Fv : Convex ℝ F := convex_closedBall _ _
  have Fi : (interior F).Nonempty :=
    ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self
      hr)⟩
  obtain ⟨u, hu, hU⟩ := cor3_actual_positive_depletion_field hd A F hA cA iA Fc Fv Fi hx hxν
  obtain ⟨_, h, _, _, _, _, _, _, _, _, _, _, _, hD, _⟩ :=
    cor3_actual_pressure_and_depletion_dual hd B F hB Fc cB Fv iB Fi
  have hS : cor3ActualDepletionRate B F x = eq15NativeDepletionRate h x :=
    (hD x hx).csSup_eq ⟨cor3ActualPressure B F u-u * x, u, hu.le, rfl⟩
  have W : cor3ActualDepletionRate A F x ≤ cor3ActualDepletionRate B F x := calc
    cor3ActualDepletionRate A F x = cor3ActualPressure A F u-u * x := hU
    _ ≤ cor3ActualPressure B F u-u * x := sub_le_sub_right
      (cor3_actual_pressure_le_of_orbit_outer_approx hd A B hA cA iA hB cB iB app hr hu) _
    _ ≤ cor3ActualDepletionRate B F x := hS.symm ▸ (hD x hx).1 ⟨u, hu.le, rfl⟩
  refine ⟨W, ?_⟩
  by_contra! over
  have h0 := cor3_actual_depletion_dual_zero_above_mean hd B F hB cB iB Fc Fv Fi hx over
  obtain ⟨_, p, _, _, _, ph, _, ps, pR, p0, _, _, _, pD, _⟩ :=
    cor3_actual_pressure_and_depletion_dual hd A F hA Fc cA Fv iA Fi
  have pS : cor3ActualDepletionRate A F x = eq15NativeDepletionRate p x :=
    (pD x hx).csSup_eq ⟨cor3ActualPressure A F u-u * x, u, hu.le, rfl⟩
  rw [pS, h0] at W
  exact (not_le_of_gt
    (eq15_native_rate_positive_below_height p ph hx (p0.symm ▸ hxν) (pR 0) ps)) W

end C181Broader

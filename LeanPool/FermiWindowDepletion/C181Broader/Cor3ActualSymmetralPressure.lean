/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq21ActualNativePressureBM
public import LeanPool.FermiWindowDepletion.C181Broader.Eq22ActualAngularScalingPressure
import LeanPool.FermiWindowDepletion.C181Broader.Cor3CommonQuotaVariational
import LeanPool.FermiWindowDepletion.C181Broader.Cor3ReflectionGeometry
import LeanPool.FermiWindowDepletion.C181Broader.Eq16ActualAngularReflection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cor3 Actual Symmetral Pressure -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Pointwise Topology

namespace C181Broader

/-- Actual central symmetral, in the momentum coordinates of the original
observed law. No equal-density rescaling is made. -/
@[expose] def cor3NativeSymmetral {d : ℕ} (F : Set (PhysicalSpace d)) :
    Set (PhysicalSpace d) := (1 / 2 : ℝ) • (F + (-F))

/-- Interior of a printed body is genuinely non-singleton in positive
physical dimension. This excludes a degenerate reflection equality case. -/
theorem cor3_actual_interior_body_nontrivial {d : ℕ} (hd : 0 < d)
    (F : Set (PhysicalSpace d)) (hi : (interior F).Nonempty) : F.Nontrivial := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨x, hx⟩ := hi
  apply (Set.nontrivial_iff_ne_singleton (interior_subset hx)).2
  intro he
  rw [he, interior_singleton] at hx
  exact hx

/-- All compact-convex-body hypotheses remain valid in the actual
reflection, Minkowski sum and half-dilate used by Corollary 3. -/
theorem cor3_actual_reflect_and_symmetral_bodies {d : ℕ} (F : Set (PhysicalSpace d))
    (hF : IsCompact F) (cF : Convex ℝ F) (iF : (interior F).Nonempty) :
    IsCompact (-F) ∧ Convex ℝ (-F) ∧ (interior (-F)).Nonempty ∧
    IsCompact (F + (-F)) ∧ Convex ℝ (F + (-F)) ∧ (interior (F + (-F))).Nonempty ∧
    IsCompact (cor3NativeSymmetral F) ∧ Convex ℝ (cor3NativeSymmetral F) ∧
      (interior (cor3NativeSymmetral F)).Nonempty := by
  have ni : (interior (-F)).Nonempty := by
    let e := Homeomorph.neg (PhysicalSpace d)
    rw [← image_neg_eq_neg]
    change (interior (e '' F)).Nonempty
    rw [← e.image_interior]
    exact iF.image _
  have si : (interior (F + (-F))).Nonempty := by
    obtain ⟨x, hx⟩ := iF
    have y : -x ∈ -F := neg_mem_neg.mpr (interior_subset hx)
    exact ⟨x + (-x), subset_interior_add_left (add_mem_add hx y)⟩
  have pi : (interior (cor3NativeSymmetral F)).Nonempty := by
    let e : PhysicalSpace d ≃ₜ PhysicalSpace d :=
      (Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num : (1 / 2 : ℝ) ≠ 0))
    change (interior (e '' (F + (-F)))).Nonempty
    rw [← e.image_interior]
    exact si.image _
  exact ⟨hF.neg, cF.neg, ni, hF.add hF.neg, cF.add cF.neg, si,
    (hF.add hF.neg).smul _, (cF.add cF.neg).smul _, pi⟩

/-- Exact Eq. (22) on the canonical original pressures at every
nonnegative field, including the unweighted zero-field limit. -/
theorem eq22_actual_canonical_pressure_scale {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (hF : IsCompact F) (cF : Convex ℝ F)
    (iF : (interior F).Nonempty) {b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) :
    cor3ActualPressure A (b • F) (b * u) = b^(d + 1) * cor3ActualPressure A F u ∧
    cor3ActualPressure (b • A) F (b * u) = b^(d + 1) * cor3ActualPressure A F u := by
  have hi (H : Set (PhysicalSpace d)) (hi : (interior H).Nonempty) :
      (interior (b • H)).Nonempty := by
    let e : PhysicalSpace d ≃ₜ PhysicalSpace d := Homeomorph.smulOfNeZero b hb.ne'
    change (interior (e '' H)).Nonempty
    rw [← e.image_interior]
    exact hi.image _
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hP, _, _, _⟩ :=
    cor3_actual_pressure_and_depletion_dual hd A F hA hF cA cF iA iF
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hQ, _, _, _⟩ :=
    cor3_actual_pressure_and_depletion_dual hd A (b • F) hA (hF.smul _) cA (cF.smul _)
      iA (hi F iF)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hR, _, _, _⟩ :=
    cor3_actual_pressure_and_depletion_dual hd (b • A) F (hA.smul _) hF (cA.smul _) cF
      (hi A iA) iF
  exact ⟨eq22_actual_native_negative_pressure_scale A F hb (hP u hu).1
      (hQ (b * u) (mul_nonneg hb.le hu)).1,
    eq22_actual_native_negative_pressure_spatial_scale A F hb (hP u hu).1
      (hR (b * u) (mul_nonneg hb.le hu)).1⟩

/-- The original canonical negative pressure strictly increases at every
positive field upon replacing a non-centrally-symmetric momentum body by
its actual central symmetral. Both use the identical aperture. -/
theorem cor3_actual_strict_symmetral_pressure {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (hF : IsCompact F) (cF : Convex ℝ F)
    (iF : (interior F).Nonempty)
    (hn : ¬∃ t : PhysicalSpace d, -F = (fun x => x + t) '' F)
    {u : ℝ} (hu : 0 < u) :
    cor3ActualPressure A F u < cor3ActualPressure A (cor3NativeSymmetral F) u := by
  obtain ⟨hN, cN, iN, hM, cM, iM, _, _, _⟩ := cor3_actual_reflect_and_symmetral_bodies F hF cF iF
  have nph : ¬∃ (t : PhysicalSpace d) (b : ℝ), 0 < b ∧
      -F = (fun x => b • x + t) '' F := by
    rintro ⟨t, b, hb, he⟩
    exact reflection_not_positive_homothetic hF.isBounded
      (cor3_actual_interior_body_nontrivial hd F iF) hn ⟨b, t, hb, he⟩
  have bm := (eq21_actual_native_pressure_bm hd A F (-F) hA cA iA hF cF iF hN cN iN hu hu).2 nph
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, p, pPos, _, _⟩ :=
    cor3_actual_pressure_and_depletion_dual hd A F hA hF cA cF iA iF
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, q, _, _, _⟩ :=
    cor3_actual_pressure_and_depletion_dual hd A (-F) hA hN cA cN iA iN
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rPos, _, _⟩ :=
    cor3_actual_pressure_and_depletion_dual hd A (F + (-F)) hA hM cA cM iA iM
  have hr := eq16_actual_negative_pressure_reflect F A hF.measurableSet (p u hu.le).1 (q u hu.le).1
  have hScale := (eq22_actual_canonical_pressure_scale hd A (F + (-F)) hA cA iA hM cM iM
    (b:=1 / 2) (u:=u + u) (by norm_num) (add_nonneg hu.le hu.le)).1
  rw [show (1 / 2 : ℝ) * (u + u)=u from by ring] at hScale
  change cor3ActualPressure A (cor3NativeSymmetral F) u =
    (1 / 2 : ℝ)^(d + 1) * cor3ActualPressure A (F + (-F)) (u + u) at hScale
  exact strict_symmetral_pressure_of_root (pPos u hu).le (rPos (u + u) (add_pos hu hu)).le hr
    hScale bm

end C181Broader

/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeRealRadiusMomentLimit
public import LeanPool.FermiWindowDepletion.C181Broader.FixedBodyPlaneHardLimit
import LeanPool.FermiWindowDepletion.C181Broader.TrueAngularTranslation
import Mathlib.Topology.Algebra.Group.Pointwise

/-! # Eq14 Actual Canonical Angular Hard Limit -/

public section
noncomputable section
open Set Filter MeasureTheory C182Fredholm
open scoped Pointwise Topology

namespace C181Broader

-- Exact centering calculation from ArbitraryConvexFermiHole; the whole
-- unrelated count and normalized-shape branch need not be imported.
private theorem eq14_hard_centered_body {d : ℕ} {F : Set (PhysicalSpace d)} {b : PhysicalSpace d}
    (hF : IsCompact F) (cF : Convex ℝ F) (hb : b ∈ interior F) :
    IsCompact (physicalTranslate (-b) F) ∧ Convex ℝ (physicalTranslate (-b) F) ∧
      (0 : PhysicalSpace d) ∈ interior (physicalTranslate (-b) F) := by
  have hC : Convex ℝ (physicalTranslate (-b) F) := by
    change Convex ℝ ((-b+·) '' F)
    exact cF.translate (-b)
  have hI := (Homeomorph.addLeft (-b)).image_interior F
  refine ⟨hF.image (continuous_const.add continuous_id), hC, ?_⟩
  rw [← show (Homeomorph.addLeft (-b)) '' interior F =
      interior (physicalTranslate (-b) F) from hI]
  exact ⟨b, hb, neg_add_cancel b⟩

private theorem eq14_hard_translate_smul {d : ℕ}
    (a : PhysicalSpace d) (H : Set (PhysicalSpace d)) (R : ℝ) :
    R • physicalTranslate a H = physicalTranslate (R • a) (R • H) := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨R • y, ⟨y, hy, rfl⟩, (smul_add R a y).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨a + y, ⟨y, hy, rfl⟩, smul_add R a y⟩

private theorem eq14_original_angular_series_translate {d : ℕ}
    (a b : PhysicalSpace d) (A F : Set (PhysicalSpace d)) (R : ℝ) :
    eq10AngularSeries (physicalTranslate b F) (R • physicalTranslate a A) 0 =
      eq10AngularSeries F (R • A) 0 := by
  rw [eq14_hard_translate_smul]
  unfold eq10AngularSeries
  exact tsum_congr (fun n =>
    congrArg ((0-1 : ℝ)^n * ·) (true_angular_coefficient_translate (R • a) b (R • A) F n))

/-- The accepted canonical fixed-body hard rate, with the actual angular
numerator and original real-R scale. Read the already verified centered
plane limit by uniqueness on the same aperture basis, then undo both
translations using the original measured Fredholm coefficients.
This is the deterministic existence part of the accepted theorem,
not a new definition of action or a strict shape/depletion statement. -/
theorem eq14_actual_canonical_hard_series_limit {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    (cA : Convex ℝ A) (cF : Convex ℝ F)
    (aI : (interior A).Nonempty) (fI : (interior F).Nonempty) :
    let f (R : ℝ) := -Real.log (eq10AngularSeries F (R • A) 0) / R^(d + 1)
    let J := limUnder atTop f
    0 < J ∧ Tendsto f atTop (𝓝 J) := by
  classical
  intro f J
  obtain ⟨a, ha⟩ := aI
  obtain ⟨b, hb⟩ := fI
  let A₀ := physicalTranslate (-a) A
  let F₀ := physicalTranslate (-b) F
  obtain ⟨hAc, cAc, oAc⟩ := eq14_hard_centered_body hA cA ha
  obtain ⟨hFc, cFc, oFc⟩ := eq14_hard_centered_body hF cF hb
  obtain ⟨act, -, -, J₀, -, hJ₀, hAct, -, hLim, -⟩ :=
    fixedBody_printed_plane_hard_limit hd A₀ F₀ hAc hFc cAc cFc oAc oFc
  have hSame (R : ℝ) (hR : 1 ≤ R) : act R = -Real.log (eq10AngularSeries F (R • A) 0) := by
    obtain ⟨I, u, _⟩ := exists_hilbertBasis
      (𝕜:=ℂ) (E:=Lp ℂ 2 ((volume : Measure (PhysicalSpace d)).restrict (R • A₀)))
    have hAngular : IsEq10SpatialAction (eq10PlaneInside F₀ (R • A₀)) 0
        (-Real.log (eq10AngularSeries F₀ (R • A₀) 0)) :=
      (eq14_actual_compact_angular_hard_action hd A₀ F₀ hAc hFc hR).2
    have hSameCentered : act R = -Real.log (eq10AngularSeries F₀ (R • A₀) 0) :=
      tendsto_nhds_unique (hAct R hR (J := I) u) (hAngular (J := I) u)
    exact hSameCentered.trans
      (congrArg (fun z : ℝ => -Real.log z) (eq14_original_angular_series_translate (-a) (-b) A F
        R))
  have hNative : Tendsto f atTop (𝓝 J₀) :=
    hLim.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun R hR =>
      congrArg (fun x : ℝ => x / R^(d + 1)) (hSame R hR))
  have hChoice : J = J₀ := hNative.limUnder_eq
  rw [hChoice]
  exact ⟨hJ₀, hNative⟩

end C181Broader

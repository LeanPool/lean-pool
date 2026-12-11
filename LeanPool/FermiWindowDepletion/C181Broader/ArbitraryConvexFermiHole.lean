/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.ActualConvexNativeHoleLaw
public import LeanPool.FermiWindowDepletion.C181Broader.TrueAngularTranslation
import Mathlib.Topology.Algebra.Group.Pointwise

/-! # Arbitrary Convex Fermi Hole -/

public section
noncomputable section
open Set MeasureTheory Filter C182Fredholm
open scoped Pointwise Topology
namespace C181Broader

private theorem centered_body {d : ℕ} {F : Set (PhysicalSpace d)} {b : PhysicalSpace d}
    (hF : IsCompact F) (cF : Convex ℝ F) (hb : b ∈ interior F) :
    IsCompact (physicalTranslate (-b) F) ∧ Convex ℝ (physicalTranslate (-b) F) ∧
      (0 : PhysicalSpace d) ∈ interior (physicalTranslate (-b) F) := by
  have hC : Convex ℝ (physicalTranslate (-b) F) := by
    change Convex ℝ ((-b+·) '' F)
    exact cF.translate (-b)
  have hI := (Homeomorph.addLeft (-b)).image_interior F
  refine ⟨hF.image (continuous_const.add continuous_id), hC, ?_⟩
  rw [← show (Homeomorph.addLeft (-b)) '' interior F = interior (physicalTranslate (-b) F) from hI]
  exact ⟨b, hb, neg_add_cancel b⟩

private theorem translate_smul {d : ℕ} (a : PhysicalSpace d) (H : Set (PhysicalSpace d)) (R : ℝ) :
    R • physicalTranslate a H = physicalTranslate (R • a) (R • H) := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨R • y, ⟨y, hy, rfl⟩, (smul_add R a y).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨a + y, ⟨y, hy, rfl⟩, smul_add R a y⟩

/-- Entire hard-hole exponent (fixed-body part) for arbitrary compact convex
windows and occupied bodies with nonempty interiors. The same raw count law
works after simultaneous recentering: translating the window shifts all
sample coordinates; translating the occupied body is a determinant gauge.
There is no coordinate normalization on the theorem's input. -/
theorem arbitrary_convex_angular_count_hole {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    (cA : Convex ℝ A) (cF : Convex ℝ F)
    (aI : (interior A).Nonempty) (fI : (interior F).Nonempty) :
    ∃ J > 0, ∀ (ρ : ℝ → Measure ℕ),
      (∀ R : ℝ, 1 ≤ R → ∀ n : ℕ, Integrable (fun k : ℕ => (k.choose n : ℝ)) (ρ R) ∧
       (∫ k : ℕ, (k.choose n : ℝ) ∂(ρ R)) = coefficient (volume.restrict (R • A))
         (eq10AngularCountKernel F) n) →
      (∀ R : ℝ, 1 ≤ R → 0 < (ρ R).real {0}) ∧
      Tendsto (fun R : ℝ => -Real.log ((ρ R).real {0}) / R^(d + 1)) atTop (𝓝 J) := by
  obtain ⟨a, ha⟩ := aI
  obtain ⟨b, hb⟩ := fI
  obtain ⟨ac, cv, ao⟩ := centered_body hA cA ha
  obtain ⟨fc, fv, fo⟩ := centered_body hF cF hb
  obtain ⟨J, hJ, limit⟩ := actual_convex_native_hole_law hd _ _ ac fc cv fv ao fo
  refine ⟨J, hJ, fun ρ law => limit ρ ?_⟩
  intro R hR n
  obtain ⟨hi, hm⟩ := law R hR n
  refine ⟨hi, ?_⟩
  rw [translate_smul, true_angular_coefficient_translate]
  exact hm

end C181Broader

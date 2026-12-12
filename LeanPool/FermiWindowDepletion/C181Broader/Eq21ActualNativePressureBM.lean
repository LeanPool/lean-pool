/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq21ActualNativeCenteredPressureBM
import all LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeCentering
import Mathlib.Tactic.Abel

/-! # Eq21 Actual Native Pressure BM -/

public section
noncomputable section
open Set
open scoped Pointwise

namespace C181Broader

/-- Independent original translations preserve the no-positive-homothety
test on the two physical bodies, without any centering ownership premise. -/
theorem eq21_actual_positive_homothety_uncenter {d : ℕ} (F G : Set (PhysicalSpace d))
    (a b t : PhysicalSpace d) {β : ℝ} (hβ : 0 < β)
    (he : physicalTranslate (-b) G = (fun x => β • x + t) '' physicalTranslate (-a) F) :
    ∃ (v : PhysicalSpace d) (r : ℝ), 0 < r ∧ G = (fun x => r • x + v) '' F := by
  refine ⟨β • (-a) + t + b, β, hβ, ?_⟩
  have h := congrArg (fun T : Set (PhysicalSpace d) => (fun x => b + x) '' T) he
  change (fun x : PhysicalSpace d => b + x) '' ((fun x => -b + x) '' G) =
    (fun x : PhysicalSpace d => b + x) '' ((fun x => β • x + t) '' ((fun x => -a + x) '' F)) at h
  simp only [image_image, add_neg_cancel_left, image_id'] at h
  refine h.trans (image_congr (fun x _ => ?_))
  rw [smul_add]
  abel

/-- Frozen C181 Broad v0.7 Pass B2 Theorem 3, Eq. (21), on the actual
all-real-radius negative counting pressure: weak for all printed bodies
and positive fields; strict for non-positive-homothetic momentum bodies.
Recentring changes no original finite angular determinants. -/
theorem eq21_actual_native_pressure_bm {d : ℕ} (hd : 0 < d)
    (A F G : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (hF : IsCompact F) (cF : Convex ℝ F)
    (iF : (interior F).Nonempty) (hG : IsCompact G) (cG : Convex ℝ G)
    (iG : (interior G).Nonempty) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    let e := ((d : ℝ) + 1)⁻¹
    ((cor3ActualPressure A F u)^e + (cor3ActualPressure A G v)^e ≤ (cor3ActualPressure A (F + G)
      (u + v))^e) ∧
    ((¬ ∃ (t : PhysicalSpace d) (b : ℝ), 0 < b ∧ G = (fun x => b • x + t) '' F) →
      (cor3ActualPressure A F u)^e + (cor3ActualPressure A G v)^e < (cor3ActualPressure A (F + G)
        (u + v))^e) := by
  obtain ⟨a, ha⟩ := iF
  obtain ⟨b, hb⟩ := iG
  obtain ⟨Fc, Fv, Fi, ρ, hρ, Fr⟩ := cor3_actual_centered_body hF cF ha
  obtain ⟨Gc, Gv, Gi, σ, hσ, Gr⟩ := cor3_actual_centered_body hG cG hb
  have S := eq21_actual_native_centered_pressure_bm hd A
    (physicalTranslate (-a) F) (physicalTranslate (-b) G)
    hA cA iA Fc Fv ⟨0, Fi⟩ Gc Gv ⟨0, Gi⟩ hρ hσ Fr Gr hu hv
  have hw := S.1
  rw [cor3_actual_translate_minkowski, cor3_actual_pressure_center_momentum,
    cor3_actual_pressure_center_momentum, cor3_actual_pressure_center_momentum] at hw
  refine ⟨hw, fun hn => ?_⟩
  have hnp : ¬ ∃ (t : PhysicalSpace d) (r : ℝ), 0 < r ∧
      physicalTranslate (-b) G = (fun x => r • x + t) '' physicalTranslate (-a) F := by
    rintro ⟨t, r, hp, he⟩
    exact hn (eq21_actual_positive_homothety_uncenter F G a b t hp he)
  have hs := S.2 hnp
  rw [cor3_actual_translate_minkowski, cor3_actual_pressure_center_momentum,
    cor3_actual_pressure_center_momentum, cor3_actual_pressure_center_momentum] at hs
  exact hs

end C181Broader

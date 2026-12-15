/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3ActualApertureExchange
public import LeanPool.FermiWindowDepletion.C181Broader.Eq21ActualNativePressureBM

/-! # Spatial version of original Eq. (21) by exact finite Fourier exchange -/
@[expose] public section
noncomputable section
open Set
open scoped Pointwise
namespace C181Broader

/-- The spatial-body form of the printed weak/strict negative pressure
inequality: the two varying bodies are spatial apertures, and the
momentum sea is the same physical F throughout. -/
theorem eq21_actual_native_spatial_pressure_bm {d : ℕ} (hd : 0 < d)
    (A B F : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (hB : IsCompact B) (cB : Convex ℝ B)
    (iB : (interior B).Nonempty) (hF : IsCompact F) (cF : Convex ℝ F)
    (iF : (interior F).Nonempty) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    let e := ((d : ℝ) + 1)⁻¹
    ((cor3ActualPressure A F u)^e + (cor3ActualPressure B F v)^e ≤
      (cor3ActualPressure (A + B) F (u + v))^e) ∧
    ((¬ ∃ (t : PhysicalSpace d) (b : ℝ), 0 < b ∧ B = (fun x => b • x + t) '' A) →
      (cor3ActualPressure A F u)^e + (cor3ActualPressure B F v)^e <
        (cor3ActualPressure (A + B) F (u + v))^e) := by
  rw [cor3_actual_pressure_exchange A F hA hF u, cor3_actual_pressure_exchange B F hB hF v,
    cor3_actual_pressure_exchange (A + B) F (hA.add hB) hF (u + v)]
  exact eq21_actual_native_pressure_bm hd F A B hF cF iF hA cA iA hB cB iB hu hv

end C181Broader

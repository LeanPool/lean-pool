/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.C202AlgebraicModel
public import LeanPool.NoisyCubicShell.U1.CubicSelectedThermalLaw

/-! # Thermal Binding -/

public section

namespace C202
open Finset Filter
open scoped Topology
attribute [local instance] Classical.propDecidable

/-- The compact Cartesian box has exactly the native three coordinate bounds. -/
theorem short_eq_native (R : ℕ) (p : Site) : short R p ↔ U1.Chi.cubicShort R p :=
  by
  constructor
  · rintro ⟨hx, hy, hz⟩ a
    cases a
    · exact hx
    · exact hy
    · exact hz
  · intro h
    exact ⟨h .x, h .y, h .z⟩

/-- The same chosen local fill is used when the exact small-species witness is available. -/
theorem fill_eq_native (N e : ℕ) [NeZero N] (he : 2 * e + 1 ≤ N) (U : Species N e) :
    fill N e U = U1.Chi.torusSmallFill N e he U :=
  by
  have h : ∃ s, localFill N e U s :=
    U1.Chi.nativeSmallSpec_has_local_fill N e he U (U1.Chi.torusSmallRoot N e U)
      (U1.Chi.torusSmallRoot_mem N e U)
  unfold fill
  rw [dite_eq_left h]
  rfl

/-- The compact standalone observable is the literal checked contour observable on each torus.
-/
theorem thermalExpectation_eq_native {W : Type*} (u : ℝ) (q : W → Site) (f : (W → Bit) → ℝ)
    (j : ℕ) : thermalExpectation u q f j = U1.Chi.selectedThermalExpect u q f j :=
  by
  let N := period j
  let e := cutoff N
  let he : 2 * e + 1 ≤ N :=
    U1.Chi.cubicWrapCutoff_legal (U1.Chi.cubicSelectedPeriod_large j)
  change U1.Chi.torusThermalExpectation N e u q f (fun G => ∑ U ∈ G, fill N e U) =
    U1.Chi.torusThermalExpectation N e u q f (U1.Chi.torusGasFill N e he)
  apply congrArg (U1.Chi.torusThermalExpectation N e u q f)
  funext G
  exact Finset.sum_congr rfl fun U _ => fill_eq_native N e he U

/-- The compact atom is the native selected thermal atom for all the admitted activities. -/
theorem heat_eq_native {W : Type*} [Fintype W] (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (q : W → Site) (v : W → Bit) : heat u q v = U1.Chi.selectedThermalAtom u hu hs q v :=
  by
  have hIndicator :
    (fun y : W → Bit => @ite ℝ (y = v) (Fintype.decidablePiFintype y v) 1 0) =
      (fun y : W → Bit => @ite ℝ (y = v) (Classical.propDecidable _) 1 0) :=
    by
    funext y
    by_cases heq : y = v
    · exact (ite_eq_left heq).trans (ite_eq_left heq).symm
    · exact (ite_eq_right heq).trans (ite_eq_right heq).symm
  have ht := U1.Chi.selectedThermalAtom_tendsto u hu hs q v
  rw [hIndicator] at ht
  unfold heat
  exact (ht.congr fun j => (thermalExpectation_eq_native u q _ j).symm).limUnder_eq

/-- Existence of the selected local limit of every finite heat cylinder. -/
theorem heat_tendsto {W : Type*} [Fintype W] (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1)
    (q : W → Site) (v : W → Bit) :
    Tendsto (thermalExpectation u q fun y => if y = v then 1 else 0) atTop (𝓝 (heat u q v)) :=
  by
  rw [heat_eq_native u hu hs q v]
  exact
    (U1.Chi.selectedThermalAtom_tendsto u hu hs q v).congr fun j =>
      (thermalExpectation_eq_native u q _ j).symm

end C202

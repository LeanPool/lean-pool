/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.C202CommonModel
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
  let a := U1.Chi.torusSmallRoot N e U
  have h :
    ∃ s : Spin N,
      U1.Chi.torusSyndrome N s = U1.Chi.torusTypedBitmap N U.val ∧
        ∀ p,
          s p ≠ 0 →
            ∃ d : Site, U1.Chi.cubicShort U.val.card d ∧ -p = a.2 + U1.Chi.torusProject N d :=
    U1.Chi.nativeSmallSpec_has_local_fill N e he U a (U1.Chi.torusSmallRoot_mem N e U)
  have hpred :
    localFill N e U = fun s : Spin N =>
      U1.Chi.torusSyndrome N s = U1.Chi.torusTypedBitmap N U.val ∧
        ∀ p,
          s p ≠ 0 →
            ∃ d : Site, U1.Chi.cubicShort U.val.card d ∧ -p = a.2 + U1.Chi.torusProject N d :=
    by
    funext s
    unfold localFill
    change
      (_ ∧
          ∀ p,
            s p ≠ 0 → ∃ d : Site, short U.val.card d ∧ -p = a.2 + U1.Chi.torusProject N d) =
        _
    simp only [short_eq_native]
    rfl
  unfold fill
  rw [hpred, dite_eq_left h]
  rfl

private theorem gasWeight_eq_native (N e : ℕ) [NeZero N] (u : ℝ) (G : Finset (Species N e)) :
    gasWeight N e u G =
      U1.OpenFace.gasWeight
        (U1.OpenFace.pairAllowed
          (fun U V : U1.Chi.TorusSmallSpec N e => U1.Chi.torusContourConflict N U.val V.val))
        (fun U => u ^ U.val.card) G :=
  by
  unfold gasWeight U1.OpenFace.gasWeight
  let allowed :=
    U1.OpenFace.pairAllowed
      (fun U V : U1.Chi.TorusSmallSpec N e => U1.Chi.torusContourConflict N U.val V.val) G
  by_cases h : ∀ U ∈ G, ∀ V ∈ G, U ≠ V → ¬conflict N U.val V.val
  · have hn : allowed := h
    exact (ite_eq_left h).trans (ite_eq_left hn).symm
  · have hn : ¬allowed := h
    exact (ite_eq_right h).trans (ite_eq_right hn).symm

private theorem gasMass_eq_native (N e : ℕ) [NeZero N] (u : ℝ) (G : Finset (Species N e)) :
    gasMass N e u G = U1.Chi.torusNativeGasMass N e u G :=
  by
  unfold gasMass U1.Chi.torusNativeGasMass U1.OpenFace.gasMass U1.OpenFace.gasPartition
  exact
    congrArg₂ (· / ·) (gasWeight_eq_native N e u G)
      (Finset.sum_congr rfl fun A _ => gasWeight_eq_native N e u A)

private theorem fills_eq_native (N e : ℕ) [NeZero N] (he : 2 * e + 1 ≤ N)
    (G : Finset (Species N e)) : (∑ U ∈ G, fill N e U) = U1.Chi.torusGasFill N e he G :=
  by
  unfold U1.Chi.torusGasFill
  exact Finset.sum_congr rfl fun U _ => fill_eq_native N e he U

private theorem thermalSum_eq_native {W : Type*} (N e : ℕ) [NeZero N] (he : 2 * e + 1 ≤ N)
    (u : ℝ) (q : W → Site) (f : (W → Bit) → ℝ) :
    (∑ G : Finset (Species N e),
        gasMass N e u G * f (fun w => (∑ U ∈ G, fill N e U) (reduceSite N (q w)))) =
      (∑ G : Finset (U1.Chi.TorusSmallSpec N e),
        U1.Chi.torusNativeGasMass N e u G *
          f (fun w => U1.Chi.torusGasFill N e he G (U1.Chi.torusProject N (q w)))) :=
  by
  apply Finset.sum_congr rfl
  intro G _
  rw [gasMass_eq_native, fills_eq_native N e he]
  rfl

/-- The compact standalone observable is the literal checked contour observable on each torus.
-/
theorem thermalExpectation_eq_native {W : Type*} (u : ℝ) (q : W → Site) (f : (W → Bit) → ℝ)
    (j : ℕ) : thermalExpectation u q f j = U1.Chi.selectedThermalExpect u q f j :=
  thermalSum_eq_native (period j) (cutoff (period j))
    (U1.Chi.cubicWrapCutoff_legal (U1.Chi.cubicSelectedPeriod_large j)) u q f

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

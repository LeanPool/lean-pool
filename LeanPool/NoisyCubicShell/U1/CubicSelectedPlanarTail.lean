/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSelectedThermalLaw

/-! # Cubic Selected Planar Tail -/

@[expose] public section

namespace U1.Chi
open Finset Filter U1.OpenFace
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Number of thermal parity defects in the finite native observation vector. -/
def thermalDefectCount {W : Type*} [Fintype W] (v : W → Bit) : ℕ :=
  ((univ : Finset W).filter (fun w => v w ≠ 0)).card

/-- The exact selected native planar tail, for any distinct finite subset of one
physical coordinate plane, with no independence assumption on thermal signs. -/
theorem selectedThermal_planar_fault_tail {W : Type*} [Fintype W] [Nonempty W] (u B : ℝ)
    (hu : 0 ≤ u) (hSmall : 629856 * u < 1) (hB : 0 ≤ B)
    (hAct : 157464 * (u * Real.exp (8 * 3 * B)) ≤ 1 / 9) (q : W → Site)
    (hiq : Function.Injective q) (axis : CubicPrime) (b : ℤ)
    (hPlane : ∀ w, axisCoordinate axis (q w) = b) :
    finiteEventMass (selectedThermalAtom u hu hSmall q)
        (fun v => (Fintype.card W : ℝ) / 4 ≤ (thermalDefectCount v : ℝ)) ≤
      Real.exp (-B * Real.sqrt (Fintype.card W : ℝ)) :=
  by
  let f (v : W → Bit) : ℝ :=
    if (Fintype.card W : ℝ) / 4 ≤ (thermalDefectCount v : ℝ) then 1 else 0
  have ht := selectedThermalExpect_tendsto u hu hSmall q f
  have h :
    (∑ v, selectedThermalAtom u hu hSmall q v * f v) ≤
      Real.exp (-B * Real.sqrt (Fintype.card W : ℝ)) :=
    by
    apply le_of_tendsto ht
    obtain ⟨r, hr⟩ := finite_observations_bounded q
    filter_upwards [cubicSelectedPeriod_tendsto.eventually
        (eventually_ge_atTop (2 * r + 1))] with
      j hj
    let N := cubicSelectedPeriod j
    let ell := cubicWrapCutoff N
    let hEll : 2 * ell + 1 ≤ N := cubicWrapCutoff_legal (cubicSelectedPeriod_large j)
    let qp := fun w => torusProject N (q w)
    let E := (univ : Finset W).image qp
    have hi : Function.Injective qp := by
      intro a b he
      exact hiq (torusShort_injective N r r (by dsimp [N]; omega) _ _ (hr a) (hr b) he)
    have hc : E.card = Fintype.card W := by
      rw [show E = univ.image qp from rfl, card_image_of_injective _ hi, card_univ]
    have hE : E.Nonempty := univ_nonempty.image _
    have hp : ∀ p ∈ E, torusAxis N axis p = (b : ZMod N) :=
      by
      intro p hp
      obtain ⟨w, _, rfl⟩ := mem_image.mp hp
      change torusAxis N axis (torusProject N (q w)) = _
      rw [torusAxis_project, hPlane w]
    have hTor := native_planar_thermal_fault_tail N ell hEll E hE axis b hp u B hu hB hAct
    rw [hc] at hTor
    refine
      (show
            selectedThermalExpect u q f j =
              finiteEventMass (torusNativeGasMass N ell u)
                (fun G =>
                  (Fintype.card W : ℝ) / 4 ≤
                    ((E.filter (fun p => torusGasFill N ell hEll G p ≠ 0)).card : ℝ))
            from ?_).le.trans
        hTor
    unfold selectedThermalExpect torusThermalExpectation finiteEventMass
    apply sum_congr rfl
    intro G _
    have he :
      (E.filter (fun p => torusGasFill N ell hEll G p ≠ 0)).card =
        thermalDefectCount (fun w => torusGasFill N ell hEll G (qp w)) :=
      by
      rw [thermalDefectCount, ← card_image_of_injective _ hi]
      congr 1
      ext p
      constructor
      · intro hp
        obtain ⟨hw, hp⟩ := mem_filter.mp hp
        obtain ⟨w, hm, rfl⟩ := mem_image.mp hw
        exact mem_image.mpr ⟨w, mem_filter.mpr ⟨hm, hp⟩, rfl⟩
      · intro hp
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hp
        exact mem_filter.mpr ⟨mem_image.mpr ⟨w, mem_univ _, rfl⟩, (mem_filter.mp hw).2⟩
    change
      torusNativeGasMass N ell u G * f (fun w => torusGasFill N ell hEll G (qp w)) =
        if
            (Fintype.card W : ℝ) / 4 ≤
              ((E.filter (fun p => torusGasFill N ell hEll G p ≠ 0)).card : ℝ) then
          torusNativeGasMass N ell u G
        else 0
    rw [he]
    unfold f
    split <;> simp
  unfold finiteEventMass
  refine
    (show
          (∑ v,
              if (Fintype.card W : ℝ) / 4 ≤ (thermalDefectCount v : ℝ) then
                selectedThermalAtom u hu hSmall q v
              else 0) =
            ∑ v, selectedThermalAtom u hu hSmall q v * f v
          from ?_).le.trans
      h
  exact sum_congr rfl fun v _ => by unfold f; split <;> simp

end
end U1.Chi

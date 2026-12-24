/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicSelectedThermalBounds

/-! # Cubic Selected Magnetization -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Thermal sign mean at the original physical center in the selected state. -/
def selectedMagnetization (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) : ℝ :=
  let : DecidableEq Unit := Classical.decEq _
  fExpectation (selectedThermalAtom u hu hs (fun _ : Unit => (0 : Site)))
    (fun x => bitSign (x ()))

theorem selectedMagnetization_readback {Z : Type*} [Fintype Z] (u : ℝ) (hu : 0 ≤ u)
    (hs : 629856 * u < 1) (Q : Z → Site) (z : Z) (hz : Q z = 0) :
    fExpectation (selectedThermalAtom u hu hs Q) (fun v => bitSign (v z)) =
      selectedMagnetization u hu hs :=
  by
  let : DecidableEq Unit := Classical.decEq _
  have h :=
    selectedThermalAtom_pullback u hu hs Q (fun _ : Unit => z) (fun v => bitSign (v ()))
  have hQ : Q ∘ (fun _ : Unit => z) = fun _ => (0 : Site) := funext fun _ => hz
  rw [hQ] at h
  simpa only [fExpectation, selectedMagnetization, Function.comp_apply] using h.symm

theorem bitSign_eq_defect (v : Bit) : bitSign v = 1 - 2 * (if v ≠ 0 then (1 : ℝ) else 0) := by
  by_cases h : v = 0 <;> simp [h, bitSign]; ring

/-- The native positive magnetization does not assume independence of the
thermal correction field. -/
theorem selectedMagnetization_pos (u : ℝ) (hu : 0 ≤ u) (hs : 629856 * u < 1) :
    0 < selectedMagnetization u hu hs :=
  by
  let : DecidableEq Unit := Classical.decEq _
  let T := selectedThermalAtom u hu hs (fun _ : Unit => (0 : Site))
  have h := selectedThermal_point_fault u hu hs (fun _ : Unit => (0 : Site)) ()
  let pf := finiteEventMass T (fun v => v () ≠ 0)
  change pf ≤ _ at h
  have he : selectedMagnetization u hu hs = 1 - 2 * pf :=
    by
    unfold selectedMagnetization fExpectation
    change (∑ v, T v * bitSign (v ())) = _
    have hval (v : Unit → Bit) :
      T v * bitSign (v ()) = T v - 2 * (if v () ≠ 0 then T v else 0) :=
      by
      rw [bitSign_eq_defect]
      by_cases hb : v () = 0 <;> simp [hb]; ring
    simp_rw [hval, sum_sub_distrib, ← mul_sum]
    rw [selectedThermalAtom_total u hu hs (fun _ : Unit => (0 : Site))]
    congr 1
    congr 1
    unfold pf finiteEventMass
    apply sum_congr rfl
    intro v _
    by_cases hb : v () = 0 <;> simp [hb]
  rw [he]
  have hden : 0 < 1 - 157464 * u := by linarith only [hs, hu]
  have hR : 157464 * u / (1 - 157464 * u) < (1 : ℝ) / 2 :=
    by
    apply (div_lt_iff₀ hden).2
    linarith only [hs]
  linarith only [h, hR]

end
end U1.Chi

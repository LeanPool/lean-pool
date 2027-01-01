/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NearFullConcentricSpatialCollars
import all LeanPool.FermiWindowDepletion.C181Broader.ReverseCellAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Eq14 Actual Packing Aperture -/

public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal Pointwise

namespace C181Broader

/-- Exact small closed cube lies in the original closed mesh cube. -/
theorem eq14_concentric_subcube_subset_closed_cell {d : ℕ} {h q : ℝ}
    (hh : 0 < h) (hq : q < 1) (k : Fin d → ℤ) :
    eq14ConcentricPhysicalSubcube h k q ⊆ eq14ClosedPhysicalMeshCell h k := by
  intro x hx i hi
  obtain ⟨hl, hr⟩ := (eq14_concentric_subcube_subset_cell hh hq k hx) i hi
  exact ⟨hl, hr.le⟩

/-- Under arbitrary positive real R the center k*h and both faces of
the chosen native Euclidean closed subcube all dilate together. -/
theorem eq14_concentric_subcube_dilate {d : ℕ} {R h q : ℝ} (hR : 0 < R)
    (k : Fin d → ℤ) :
    eq14ConcentricPhysicalSubcube (R * h) k q ⊆ R • eq14ConcentricPhysicalSubcube h k q := by
  intro x hx
  rw [mem_smul_set_iff_inv_smul_mem₀ hR.ne']
  intro i hi
  have hx' := hx i hi
  change (k i : ℝ) * (R * h) - q * (R * h) / 2 ≤ x.ofLp i ∧
    x.ofLp i ≤ (k i : ℝ) * (R * h) + q * (R * h) / 2 at hx'
  change (k i : ℝ) * h-q * h / 2 ≤ (R⁻¹ • x).ofLp i ∧
    (R⁻¹ • x).ofLp i ≤ (k i : ℝ) * h + q * h / 2
  rw [PiLp.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  exact ⟨(le_div_iff₀ hR).2 (by nlinarith only [hx'.1]),
    (div_le_iff₀ hR).2 (by nlinarith only [hx'.2])⟩

/-- Near-full selected spatial size in the true aperture, keeping one
fixed finite family for all large real radii. The same outer cubes are
pairwise disjoint (not merely up to a null boundary). -/
theorem eq14_actual_packing_aperture {d : ℕ} (A : Set (PhysicalSpace d)) (hA : IsCompact A)
    (ca : Convex ℝ A) {a : ℝ} (ha : 0 ≤ a) (haA : a < volume.real A) :
    ∃ h : ℝ, 0 < h ∧ ∃ J : Finset (Fin d → ℤ), a < (J.card : ℝ) * h^d ∧
      ∀ {R q : ℝ}, 0 < R → q < 1 →
        (∀ i : J, eq14ConcentricPhysicalSubcube (R * h) i.val q ⊆ R • A) ∧
        (∀ i j : J, i ≠ j → Disjoint (eq14ConcentricPhysicalSubcube (R * h) i.val q)
          (eq14ConcentricPhysicalSubcube (R * h) j.val q)) := by
  let a' := ENNReal.ofReal a
  have ha' : a' < volume A := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
    hA.measure_lt_top.ne).mp (by simpa only [a', ENNReal.toReal_ofReal ha, measureReal_def] using
      haA)
  obtain ⟨h, hh, P, hP⟩ := eq14_near_full_interior_mesh_family A hA ca a' ha'
  let e : Eq14InteriorMeshIndex A h ↪ (Fin d → ℤ) :=
    ⟨Subtype.val, Subtype.val_injective⟩
  let J := P.map e
  have hc : J.card = P.card := Finset.card_map e
  rw [eq14_finite_interior_mesh_volume A hh P] at hP
  have hv : a < (J.card : ℝ) * h^d := by
    rw [hc]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha).mp hP
  refine ⟨h, hh, J, hv, ?_⟩
  intro R q hR hq
  refine ⟨?_, ?_⟩
  · intro i
    obtain ⟨j, _, hij⟩ := Finset.mem_map.1 i.property
    change j.val = i.val at hij
    rw [← hij]
    exact (eq14_concentric_subcube_dilate hR j.val).trans
      (smul_set_mono (((eq14_concentric_subcube_subset_closed_cell hh hq j.val).trans
        j.property).trans interior_subset))
  · intro i j hne
    have hij : i.val ≠ j.val := fun h => hne (Subtype.ext h)
    exact (disjoint_frequencyCell (mul_pos hR hh) hij).mono
      (eq14_concentric_subcube_subset_cell (mul_pos hR hh) hq i.val)
      (eq14_concentric_subcube_subset_cell (mul_pos hR hh) hq j.val)

end C181Broader

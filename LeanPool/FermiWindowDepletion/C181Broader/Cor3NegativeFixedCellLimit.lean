/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeDirectionalRoof
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellHardActionLimit
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellGramGrade
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact fixed-s negative-tilt torus pressure limit
The physical aperture, grid, discount, and directional integrand use the same cell.
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Pointwise
namespace C181Broader

/-- The literal small-cell angular hole complement used in Appendix A. -/
def cor3PhysicalClosedExterior {d : ℕ} (s : ℝ) (A : Set (PhysicalSpace d)) :
    Set (UnitAddTorus (Fin d)) :=
  (interior ((fun x : PhysicalSpace d ↦ fun i ↦
    ((s / (2 * Real.pi) * x.ofLp i : ℝ) : UnitAddCircle)) '' A))ᶜ

/-- The actual finite-s negative field action on nF at R=s·n converges to
the integral of the original nonnegative weighted roof, multiplied by
2/s^(d+1). The same physical closed exterior, ordered grade, original
torus aperture and tilt are used throughout. -/
theorem cor3_negative_fixed_cell_torus_limit {d : ℕ} (hd : 0 < d)
    (F : Set (Fin d → ℝ)) (hF : IsCompact F) (hFv : Convex ℝ F)
    (A : Set (PhysicalSpace d)) (hA : IsCompact A) (hAv : Convex ℝ A)
    {s u Amax D : ℝ} (hs : 0 < s) (hu : 0 ≤ u) (hD : 0 ≤ D)
    (body : ∀ x ∈ A, ‖x‖ ≤ Amax) (small : s * Amax ≤ Real.pi / 4)
    (hbox : ∀ x ∈ F, ∀ i, |x i| ≤ D) :
    let E := cor3PhysicalClosedExterior s A
    ∃ (K : ℕ → Finset (LaurentModes d)) (g : (Fin d → ℝ) → ℝ) (act : ℕ → ℝ),
      (∀ n k, k ∈ K n ↔ k ∈ fixedCellLaurentGrade F n) ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ u * s / 2) ∧
      (∀ x ∉ interior F, g x = 0) ∧ Integrable g volume ∧
      (∀ x ∈ interior F, ∀ k : ℕ → LaurentModes d,
        (∀ᶠ n : ℕ in atTop, k n ∈ fixedCellLaurentGrade F n) →
        Tendsto (fun n ↦ fun i ↦ ((k n) i : ℝ) / (n : ℝ)) atTop (𝓝 x) →
        Tendsto (fun n ↦ -cor3NegativeMonicLog F E s u n (k n) / (n : ℝ)) atTop (𝓝 (g x))) ∧
      (∀ (n : ℕ), 0 < n → ∃ (hL : 0 < 2 * Real.pi * (n : ℝ))
        (iA : (s * (n : ℝ)) • A ⊆ centralSpatialCell (inv_pos.mpr hL)),
          IsEq10SpatialAction (eq10TorusInside (inv_pos.mpr hL) (K n) ((s * (n : ℝ)) • A) iA)
            (Real.exp (-(u * (s * (n : ℝ))))) (act n)) ∧
      Tendsto (fun n ↦ act n / (s * (n : ℝ))^(d + 1)) atTop
        (𝓝 ((2 : ℝ) * (∫ x, g x ∂volume) / s^(d + 1))) := by
  classical
  intro E
  obtain ⟨M, hM⟩ := hF.isBounded.subset_closedBall (0 : Fin d → ℝ)
  let V := (volume : Measure (Fin d → ℝ)).real (Metric.closedBall 0 (M + 1))
  let C := max 1 (max ((cor3NegativeRoofArcBase * (D + 2)^2)^d) (V^2))
  have grd (n : ℕ) : ∃ K : Finset (LaurentModes d),
      ∀ k, k ∈ K ↔ k ∈ fixedCellLaurentGrade F n := by
    obtain ⟨K, e, hK, _⟩ := fixedCell_exact_grade_enumeration (n:=n) F hF
    exact ⟨K, hK⟩
  let K (n : ℕ) := (grd n).choose
  have hK (n : ℕ) := (grd n).choose_spec
  obtain ⟨g, g₁, g₂, hInt, hDir, hAvg⟩ :=
    cor3_negative_directional_roof_and_lattice_average F hF hFv E hs.le hu
  have dat (n : ℕ) (hn : 0 < n) : ∃ a : ℝ,
      (∃ (hL : 0 < 2 * Real.pi * (n : ℝ))
        (iA : (s * (n : ℝ)) • A ⊆ centralSpatialCell (inv_pos.mpr hL)),
        IsEq10SpatialAction (eq10TorusInside (inv_pos.mpr hL) (K n) ((s * (n : ℝ)) • A) iA)
          (Real.exp (-(u * (s * (n : ℝ))))) a) ∧
      0 ≤ a + 2 * (∑ k ∈ K n, cor3NegativeMonicLog F E s u n k) ∧
      a + 2 * (∑ k ∈ K n, cor3NegativeMonicLog F E s u n k) ≤
        ((K n).card : ℝ) * (Real.log C + 2 * (d : ℝ) * Real.log (n : ℝ)) := by
    have hL : 0 < 2 * Real.pi * (n : ℝ) := mul_pos (by positivity) (Nat.cast_pos.mpr hn)
    let H := (s * (n : ℝ)) • A
    obtain ⟨_, hSmall, inside⟩ := fixedCell_physical_geometry hn A hs body small hL
    have same := fixedCell_printed_same_angular_window hn s A hL inside
    obtain ⟨K', a, hK', ha, hlo, hhi⟩ :=
      cor3_negative_torus_finite_log_error hd hn F hF hD hbox hM hL hs.le hu H
        (hA.smul _) (hAv.smul _) hSmall inside
    have ke : K' = K n := Finset.ext (fun k ↦ (hK' k).trans ((hK n) k).symm)
    subst K'
    refine ⟨a, ⟨hL, inside, ?_⟩, ?_⟩
    · rw [show u * (s * (n : ℝ)) = u * s * (n : ℝ) by ring]
      exact @ha
    · rw [same] at hlo hhi
      exact ⟨hlo, hhi⟩
  let act (n : ℕ) : ℝ := if hn : 0 < n then (dat n hn).choose else 0
  have hAct (n : ℕ) (hn : 0 < n) := (dat n hn).choose_spec
  let err (n : ℕ) := act n + 2 * (∑ k ∈ K n, cor3NegativeMonicLog F E s u n k)
  have herr (n : ℕ) (hn : 0 < n) :
      0 ≤ err n ∧ err n ≤ ((K n).card : ℝ) * (Real.log C + 2 * (d : ℝ) * Real.log (n : ℝ)) := by
    simpa only [err, act, dite_eq_left hn] using (hAct n hn).2
  have hC : 1 ≤ C := le_max_left _ _
  have hErr₀ := cor3_negative_grade_log_error_tendsto hM K (fun n k h ↦ ((hK n) k).1 h) hC err herr
  have nlimit : Tendsto (fun n : ℕ ↦ act n / (n : ℝ)^(d + 1)) atTop
      (𝓝 ((2 : ℝ) * (∫ x, g x ∂volume))) := by
    have sum := hErr₀.add ((hAvg K hK).const_mul (2 : ℝ))
    rw [zero_add] at sum
    apply sum.congr
    intro n
    dsimp only [err]
    ring
  refine ⟨K, g, act, hK, g₁, g₂, hInt, hDir, ?_, ?_⟩
  · intro n hn
    simpa only [act, dite_eq_left hn] using (hAct n hn).1
  · apply (nlimit.div_const (s^(d + 1))).congr
    intro n
    simp only [div_div, mul_pow, mul_comm ((n : ℝ)^(d + 1)) (s^(d + 1))]

end C181Broader

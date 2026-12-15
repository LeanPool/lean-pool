/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeTorusLogError
public import LeanPool.FermiWindowDepletion.C181Broader.Eq50FixedCellWeightedInteriorLimit
public import LeanPool.FermiWindowDepletion.C181Broader.Eq50FixedCellWeightedExactLatticeDCT
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellGramGrade
import all LeanPool.FermiWindowDepletion.C181Broader.Cor3NegativeWeightedLaurent
import Mathlib.Tactic.Linarith

/-! # The exact Eq. (23) crosswalk and signed directional roof DCT
Only the neutral two-cut norm/directional analysis is used; the
positive-count-tilt Eq. (50) determinant identity is not used here.
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Pointwise
namespace C181Broader

private theorem cut_sup_le_full {d : ℕ} (E : Set (UnitAddTorus (Fin d))) (p : LaurentCoeffs d) :
    fixedCellHardSup E p ≤ fixedCellHardSup univ p := by
  by_cases hE : E.Nonempty
  · apply csSup_le (hE.image _)
    rintro _ ⟨x, hx, rfl⟩
    exact le_csSup (hardSup_bdd univ p) ⟨x, mem_univ x, rfl⟩
  · rw [not_nonempty_iff_eq_empty.mp hE]
    simp only [fixedCellHardSup, image_empty, Real.sSup_empty]
    exact hardSup_nonneg univ p

private theorem full_sup_eq_two_cut {d : ℕ} (E : Set (UnitAddTorus (Fin d))) (p : LaurentCoeffs
  d) :
    fixedCellHardSup univ p = max (fixedCellHardSup E p) (fixedCellHardSup Eᶜ p) := by
  apply le_antisymm ?_ (max_le (cut_sup_le_full E p) (cut_sup_le_full Eᶜ p))
  apply csSup_le (univ_nonempty.image _)
  rintro _ ⟨x, hx, rfl⟩
  by_cases he : x ∈ E
  · exact (le_csSup (hardSup_bdd E p) ⟨x, he, rfl⟩).trans (le_max_left _ _)
  · exact (le_csSup (hardSup_bdd Eᶜ p) ⟨x, he, rfl⟩).trans (le_max_right _ _)

/-- The printed exterior/full-torus maximum is identically the neutral
two-cut maximum with the exterior as the undiscounted set, at every
physical nonnegative strength. This is equality of norms, not an
exchange of signs for any aperture determinant. -/
theorem cor3_negative_sup_eq_two_cut {d n : ℕ} (E : Set (UnitAddTorus (Fin d))) {s u : ℝ}
    (hs : 0 ≤ s) (hu : 0 ≤ u) (p : LaurentCoeffs d) :
    cor3NegativeWeightedSup E s u n p = eq50FixedCellWeightedSup E u s n p := by
  let a := Real.exp (-(u * s * (n : ℝ)) / 2)
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have ha₁ : a ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (mul_nonneg hu hs) (Nat.cast_nonneg n))) (by norm_num))
  have hd : a * fixedCellHardSup E p ≤ fixedCellHardSup E p := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha₁ (hardSup_nonneg E p)
  change max (fixedCellHardSup E p) (a * fixedCellHardSup univ p) =
    max (fixedCellHardSup E p) (a * fixedCellHardSup Eᶜ p)
  rw [full_sup_eq_two_cut E p, mul_max_of_nonneg _ _ ha]
  exact le_antisymm (max_le (le_max_left _ _)
    (max_le (hd.trans (le_max_left _ _)) (le_max_right _ _)))
    (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)))

/-- The actual negative-field log infimum is exactly the two-cut log
infimum used by the directional and lattice-average lemmas. -/
theorem cor3_negative_monic_log_eq_two_cut {d n : ℕ} (F : Set (Fin d → ℝ))
    (E : Set (UnitAddTorus (Fin d))) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u)
    (k : LaurentModes d) :
    cor3NegativeMonicLog F E s u n k = eq50FixedCellWeightedPrintedT F E u s n k := by
  unfold cor3NegativeMonicLog eq50FixedCellWeightedPrintedT eq50FixedCellWeightedChebyshev
  congr 2
  ext a
  simp only [cor3NegativeMonicValues, eq50FixedCellWeightedSupValues,
    cor3_negative_sup_eq_two_cut E hs hu]

/-- Actual fixed-cut directional negative-field roof and its lattice
integral, at the original grade nF. The roof is the negative normalized
monic cost on interior F and is exactly zero off the interior. -/
theorem cor3_negative_directional_roof_and_lattice_average {d : ℕ}
    (F : Set (Fin d → ℝ)) (hF : IsCompact F) (cF : Convex ℝ F)
    (E : Set (UnitAddTorus (Fin d))) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    ∃ g : (Fin d → ℝ) → ℝ,
      (∀ x, 0 ≤ g x ∧ g x ≤ u * s / 2) ∧
      (∀ x ∉ interior F, g x = 0) ∧ Integrable g volume ∧
      (∀ x ∈ interior F, ∀ k : ℕ → LaurentModes d,
        (∀ᶠ n : ℕ in atTop, k n ∈ fixedCellLaurentGrade F n) →
        Tendsto (fun n ↦ fun i ↦ ((k n) i : ℝ) / (n : ℝ)) atTop (𝓝 x) →
        Tendsto (fun n ↦ -cor3NegativeMonicLog F E s u n (k n) / (n : ℝ)) atTop (𝓝 (g x))) ∧
      (∀ K : ℕ → Finset (LaurentModes d),
        (∀ n k, k ∈ K n ↔ k ∈ fixedCellLaurentGrade F n) →
        Tendsto (fun n ↦ -(∑ k ∈ K n, cor3NegativeMonicLog F E s u n k) / (n : ℝ)^(d + 1))
          atTop (𝓝 (∫ x, g x ∂volume))) := by
  classical
  let ex (x : Fin d → ℝ) (hx : x ∈ interior F) :=
    eq50_fixed_cell_weighted_interior_directional_limit cF E hu hs hx
  let φ (x : Fin d → ℝ) := if hx : x ∈ interior F then (ex x hx).choose else 0
  let g : (Fin d → ℝ) → ℝ := -(interior F).indicator φ
  have hxφ {x : Fin d → ℝ} (hx : x ∈ interior F) :
      φ x = (ex x hx).choose := dite_eq_left hx
  have hDir (x : Fin d → ℝ) (hx : x ∈ interior F) (k : ℕ → LaurentModes d)
      (hk : ∀ᶠ n : ℕ in atTop, k n ∈ fixedCellLaurentGrade F n)
      (hc : Tendsto (fun n ↦ fun i ↦ ((k n) i : ℝ) / (n : ℝ)) atTop (𝓝 x)) :
      Tendsto (fun n ↦ eq50FixedCellWeightedPrintedT F E u s n (k n) / (n : ℝ)) atTop (𝓝 (φ x))
        := by
    rw [hxφ hx]
    exact (ex x hx).choose_spec.2 k hk hc
  have auxK (n : ℕ) : ∃ K : Finset (LaurentModes d),
      ∀ k, k ∈ K ↔ k ∈ fixedCellLaurentGrade F n := by
    obtain ⟨K, e, hK, _⟩ := fixedCell_exact_grade_enumeration (n:=n) F hF
    exact ⟨K, hK⟩
  let K₀ (n : ℕ) := (auxK n).choose
  have hK₀ (n : ℕ) := (auxK n).choose_spec
  have hInt := (eq50_fixed_cell_weighted_exact_lattice_dct F hF cF E hu hs K₀ hK₀ φ hDir).1
  refine ⟨g, ?_, ?_, hInt.neg, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ interior F
    · have h := (ex x hx).choose_spec.1
      rw [show g x = -(ex x hx).choose from by simp only [g, Pi.neg_apply, indicator_of_mem hx, hxφ
        hx]]
      exact ⟨neg_nonneg.mpr h.2, by linarith only [h.1]⟩
    · simp only [g, Pi.neg_apply, indicator_of_notMem hx, neg_zero]
      exact ⟨le_rfl, div_nonneg (mul_nonneg hu hs) (by norm_num)⟩
  · intro x hx
    simp only [g, Pi.neg_apply, indicator_of_notMem hx, neg_zero]
  · intro x hx k hk hc
    have h := (hDir x hx k hk hc).neg
    simpa only [cor3_negative_monic_log_eq_two_cut F E hs hu, g, Pi.neg_apply,
      indicator_of_mem hx, neg_div] using h
  · intro K hK
    have hz := ((eq50_fixed_cell_weighted_exact_lattice_dct F hF cF E hu hs K hK φ hDir).2.1).neg
    have hIntg : (∫ x, g x ∂volume) = -(∫ x, (interior F).indicator φ x ∂volume) := by
      exact integral_neg _
    rw [hIntg]
    simpa only [cor3_negative_monic_log_eq_two_cut F E hs hu, neg_div] using hz

end C181Broader

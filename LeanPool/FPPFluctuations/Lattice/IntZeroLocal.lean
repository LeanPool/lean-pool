/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
import LeanPool.FPPFluctuations.Lattice.IntLimitLogic
import LeanPool.FPPFluctuations.Lattice.IntZeroLocal.Miss
import LeanPool.FPPFluctuations.Lattice.IntZeroLocal.NullHits
import LeanPool.FPPFluctuations.Lattice.IntZeroLocal.Window
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.Tactic.Ring

/-! Local finiteness of the zero projections and the absence of a match between
independent layers, as in intrinsic.tex, lines 445–459 and 507. -/

public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem int_zero_start_projection_ae_locally_finite
    (P : Measure intEpiSpace) [IsProbabilityMeasure P] (γ e f : ℝ)
    (hnull : ∀ x : ℝ, P {E : intEpiSpace | x ∈ intZeroProjection E (Icc e f) γ} = 0)
    (hind : ∀ a b c d : ℝ, a ≤ b → b < c → c ≤ d →
      let A := {E : intEpiSpace | intEpiHit E (Icc a b) (Icc e f) γ 0}
      let B := {E : intEpiSpace | intEpiHit E (Icc c d) (Icc e f) γ 0}
      P (A ∩ B) = P A * P B) :
    ∀ᵐ E ∂P, ∀ I : Set ℝ, IsCompact I → (intZeroProjection E (Icc e f) γ ∩ I).Finite := by
  refine int_zero_projection_locally_finite P (fun E => intZeroProjection E (Icc e f) γ)
    (fun E => int_isClosed_zeroProjection E _ isCompact_Icc γ) ?_ hnull ?_
  · intro I hI
    rw [int_zero_projection_window_eq_hit]
    exact (int_isClosed_epiHit hI isCompact_Icc γ 0).measurableSet
  · intro a b c d hbc
    rw [int_zero_projection_window_eq_hit (Icc a b), int_zero_projection_window_eq_hit (Icc c d)]
    by_cases hab : a ≤ b
    · by_cases hcd : c ≤ d
      · exact hind a b c d hab hbc hcd
      · simp [Icc_eq_empty hcd, intEpiHit]
    · simp [Icc_eq_empty hab, intEpiHit]

private theorem int_reverse_tilted_reach (E : intEpiSpace) (x y γ : ℝ)
    (h : intEpiReach E x y (γ * (y - x))) :
    intEpiReach (intReverseEpi E) (-y) (-x) (γ * (-x - -y)) := by
  have heq : -x - -y = y - x := by ring
  rw [heq, intEpiReach, int_reverseEpi_carrier]
  exact ⟨↑((x, y, γ * (y - x)) : ℝ × ℝ × ℝ), h, rfl⟩

private theorem int_zero_terminal_projection_ae_finite
    (P : Measure intEpiSpace) (γ a b : ℝ) (J : Set ℝ) (hJ : IsCompact J)
    (hrev : P.map intReverseEpi = P)
    (hfinite : ∀ᵐ E ∂P, ∀ I : Set ℝ, IsCompact I →
      (intZeroProjection E (Icc (-b) (-a)) γ ∩ I).Finite) :
    ∀ᵐ E ∂P, {y ∈ J | ∃ x ∈ Icc a b, intEpiReach E x y (γ * (y - x))}.Finite := by
  let neg : ℝ → ℝ := fun y => -y
  have hneg : Function.Injective neg := neg_injective
  have hmap : MeasureTheory.QuasiMeasurePreserving intReverseEpi P P :=
    ⟨int_continuous_reverseEpi.measurable.aemeasurable, by rw [hrev]⟩
  filter_upwards [hmap.ae hfinite] with E hE
  have hnegJ : IsCompact (neg '' J) := hJ.image continuous_neg
  refine ((hE _ hnegJ).preimage hneg.injOn).subset ?_
  rintro y ⟨hy, x, hx, hxy⟩
  exact ⟨⟨-x, ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩, int_reverse_tilted_reach E x y γ hxy⟩,
    mem_image_of_mem neg hy⟩

private theorem int_ae_no_zero_match_of_ae_windows
    (P : Measure (intEpiSpace × intEpiSpace)) (γ : ℝ)
    (hwin : ∀ n : ℕ, ∀ᵐ E ∂P, ∀ x ∈ Icc (-(n : ℝ)) n,
      ∀ y ∈ Icc (-(n : ℝ)) n, ∀ z ∈ Icc (-(n : ℝ)) n,
        ¬ (intEpiReach E.1 x y (γ * (y - x)) ∧ intEpiReach E.2 y z (γ * (z - y)))) :
    ∀ᵐ E ∂P, ∀ x y z : ℝ, ¬ (intEpiReach E.1 x y (γ * (y - x)) ∧
      intEpiReach E.2 y z (γ * (z - y))) := by
  filter_upwards [ae_all_iff.mpr hwin] with E hE
  intro x y z
  obtain ⟨n, hn⟩ := exists_nat_ge (max |x| (max |y| |z|))
  have hx : |x| ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have hy : |y| ≤ (n : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hz : |z| ≤ (n : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  exact hE n x (abs_le.mp hx) y (abs_le.mp hy) z (abs_le.mp hz)

/-- Independent layers almost surely have no common position where a zero path
ends in the first layer and a zero path starts in the second layer. -/
theorem int_zero_layers_no_match
    (L : ProbabilityMeasure intEpiSpace) (γ : ℝ)
    (hstat : ∀ d : ℝ, (L : Measure intEpiSpace).map (intTranslateEpi d) = L)
    (hrev : (L : Measure intEpiSpace).map intReverseEpi = L)
    (hpos : ∀ U V : Set (ℝ × ℝ × ℝ), IsCompact U → IsCompact V →
      (L : Measure intEpiSpace) (intMiss U) * (L : Measure intEpiSpace) (intMiss V) ≤
        (L : Measure intEpiSpace) (intMiss (U ∪ V)))
    (hind : ∀ a b c d e f : ℝ, a ≤ b → b < c → c ≤ d → e ≤ f →
      let A := {E : intEpiSpace | intEpiHit E (Icc a b) (Icc e f) γ 0}
      let B := {E : intEpiSpace | intEpiHit E (Icc c d) (Icc e f) γ 0}
      (L : Measure intEpiSpace) (A ∩ B) = (L : Measure intEpiSpace) A * (L : Measure intEpiSpace) B)
    (hno : ¬ ∃ x y : ℝ, ∀ᵐ E ∂(L : Measure intEpiSpace),
      intEpiReach E x y (γ * (y - x))) :
    ∀ᵐ E ∂((L : Measure intEpiSpace).prod (L : Measure intEpiSpace)),
      ∀ x y z : ℝ, ¬ (intEpiReach E.1 x y (γ * (y - x)) ∧
        intEpiReach E.2 y z (γ * (z - y))) := by
  let P : Measure intEpiSpace := L
  let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (L : Measure intEpiSpace))
  have hnull (x e f : ℝ) : P {E : intEpiSpace | x ∈ intZeroProjection E (Icc e f) γ} = 0 :=
    int_zero_projection_point_null P γ hstat hpos hind (fun x y h => hno ⟨x, y, h⟩) x e f
  apply int_ae_no_zero_match_of_ae_windows (P.prod P) γ
  intro n
  let W := Icc (-(n : ℝ)) n
  have hW : IsCompact W := isCompact_Icc
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hwle : -(n : ℝ) ≤ n := (neg_nonpos.mpr hn).trans hn
  have hfinite := int_zero_start_projection_ae_locally_finite P γ (-(n : ℝ)) n
    (fun x => hnull x _ _) (fun a b c d hab hbc hcd => hind a b c d _ _ hab hbc hcd hwle)
  have hterminal := int_zero_terminal_projection_ae_finite P γ (-(n : ℝ)) n W hW hrev
    (by simpa only [neg_neg] using hfinite)
  exact int_ae_no_zero_match_in_windows P P W W W hW hW hW γ hterminal (fun y => hnull y _ _)

end FPPLattice

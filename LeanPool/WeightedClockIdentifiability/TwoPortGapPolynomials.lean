/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.ControlledReadingPolynomials
public import LeanPool.WeightedClockIdentifiability.ActualTwoPort29
public import LeanPool.WeightedClockIdentifiability.PositiveGenericSet

/-! Actual DRE11 response gaps as rate polynomials. Connectivity replaces
global sensor support. Nonzero boundary witnesses are still supplied separately;
this module does not construct a graph seed or claim that continuity alone
establishes algebraic genericity. -/

@[expose] public section

namespace CXS6106n.TwoPortGapPolynomials
open Matrix CXS61.PhysicalResponse CXS61.PartialStationarity
open PhysicalTransferPolynomials ControlledReadingPolynomials
open ConnectedEdgeResponse SelectedSupportDeterminants SupportSeparation
open ActualTwoPort29 PositiveGenericSet
open scoped BigOperators
noncomputable section
variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- The index type for nonvanishing gaps in the two-port chart. -/
abbrev GapIndex := {F : Finset (Fin 5) // F ∈ family29.erase ∅}

/-- The ambient rate multiplier for a supported increment on the selected edges. -/
def multiplier (cell : Fin 5 → E) (F : Finset (Fin 5)) (d : ℝ) : E → ℝ :=
  fun e => 1 + liftIncrement cell F d e

/-- The numerator in the rational certificate. -/
def numerator (src dst : E → Fin (n + 1)) (cell : Fin 5 → E)
    (F : Finset (Fin 5)) (d : ℝ) : RatePolynomial E :=
  controlledDenominatorB src dst (multiplier cell F d)

/-- The denominator in the rational certificate. -/
def denominator (src dst : E → Fin (n + 1)) (cell : Fin 5 → E)
    (F : Finset (Fin 5)) (d : ℝ) : RatePolynomial E :=
  controlledDenominatorA src dst (multiplier cell F d)

/-- The factor associated with a nonzero gap in the chart. -/
def gapFactor (src dst : E → Fin (n + 1)) (cell : Fin 5 → E)
    (F : Finset (Fin 5)) : RatePolynomial E :=
  numerator src dst cell F 1 * denominator src dst cell F 2 -
    numerator src dst cell F 2 * denominator src dst cell F 1

/-- The generator `L` with the specified controls applied. -/
def controlledL (src dst : E → Fin (n + 1)) (cell : Fin 5 → E)
    (f r : E → ℝ) (F : Finset (Fin 5)) (d : ℝ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  rateGenerator src dst (fun e => multiplier cell F d e * f e)
    (fun e => multiplier cell F d e * r e)

lemma eval_numerator (src dst : E → Fin (n + 1)) (cell : Fin 5 → E)
    (f r : E → ℝ) (F : Finset (Fin 5)) (d : ℝ) :
    evaluation f r (numerator src dst cell F d) =
      (killed (controlledL src dst cell f r F d)).det :=
  eval_controlledDenominatorB src dst f r (multiplier cell F d)

lemma eval_denominator (src dst : E → Fin (n + 1)) (cell : Fin 5 → E)
    (f r : E → ℝ) (F : Finset (Fin 5)) (d : ℝ) :
    evaluation f r (denominator src dst cell F d) =
      (normalized (controlledL src dst cell f r F d)).det :=
  eval_controlledDenominatorA src dst f r (multiplier cell F d)

lemma eval_gapFactor (src dst : E → Fin (n + 1)) (cell : Fin 5 → E)
    (f r : E → ℝ) (F : Finset (Fin 5)) :
    evaluation f r (gapFactor src dst cell F) =
      (killed (controlledL src dst cell f r F 1)).det *
        (normalized (controlledL src dst cell f r F 2)).det -
      (killed (controlledL src dst cell f r F 2)).det *
        (normalized (controlledL src dst cell f r F 1)).det := by
  unfold gapFactor
  rw [(evaluation f r).map_sub, (evaluation f r).map_mul, (evaluation f r).map_mul]
  rw [eval_numerator,eval_denominator,eval_numerator,eval_denominator]

/-- Cramer's identity applies also to the zero-boundary graph witness once
its actual normalization determinant is nonzero. -/
lemma law_root_det (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hM : (normalized L).det ≠ 0) :
    law L 0 = (killed L).det / (normalized L).det := by
  have h := congrFun ((normalized L).det_smul_inv_mulVec_eq_cramer
    (Pi.single 0 1) (isUnit_iff_ne_zero.mpr hM)) 0
  rw [Matrix.cramer_apply,root_cramer_numerator] at h
  apply (eq_div_iff hM).mpr
  simpa [law,smul_eq_mul,mul_comm] using h

/-- This is an equality about the actual inverse-defined stationary reading,
not an assumed scalar coefficient representation. -/
theorem gapFactor_reading_identity (src dst : E → Fin (n + 1))
    (cell : Fin 5 → E) (f r : E → ℝ) (F : Finset (Fin 5)) (θ : ℝ)
    (h1 : (normalized (controlledL src dst cell f r F 1)).det ≠ 0)
    (h2 : (normalized (controlledL src dst cell f r F 2)).det ≠ 0) :
    ConnectedEdgeResponse.reading src dst f r θ (liftIncrement cell F 1) -
      ConnectedEdgeResponse.reading src dst f r θ (liftIncrement cell F 2) =
      θ * evaluation f r (gapFactor src dst cell F) /
        ((normalized (controlledL src dst cell f r F 1)).det *
          (normalized (controlledL src dst cell f r F 2)).det) := by
  change θ * law (controlledL src dst cell f r F 1) 0 -
    θ * law (controlledL src dst cell f r F 2) 0 = _
  rw [law_root_det _ h1,law_root_det _ h2,eval_gapFactor]
  field_simp

theorem gapFactor_ne_zero_iff_readings_ne (src dst : E → Fin (n + 1))
    (cell : Fin 5 → E) (f r : E → ℝ) (F : Finset (Fin 5)) (θ : ℝ)
    (hθ : θ ≠ 0)
    (h1 : (normalized (controlledL src dst cell f r F 1)).det ≠ 0)
    (h2 : (normalized (controlledL src dst cell f r F 2)).det ≠ 0) :
    evaluation f r (gapFactor src dst cell F) ≠ 0 ↔
      ConnectedEdgeResponse.reading src dst f r θ (liftIncrement cell F 1) ≠
        ConnectedEdgeResponse.reading src dst f r θ (liftIncrement cell F 2) := by
  have hd := gapFactor_reading_identity src dst cell f r F θ h1 h2
  constructor
  · intro hg heq
    have hn := div_ne_zero (mul_ne_zero hθ hg) (mul_ne_zero h1 h2)
    apply hn
    rw [← hd,heq,sub_self]
  · intro hr hg
    apply hr
    apply sub_eq_zero.mp
    rw [hd,hg,mul_zero,zero_div]

theorem positive_gapFactor_nonflat (m : PhysicalTwoPort n E)
    (hg : ∀ F ∈ family29, F ≠ ∅ →
      evaluation m.f m.r (gapFactor m.src m.dst m.cell F) ≠ 0) :
    PhysicalTwoPort.Nonflat29 m := by
  intro F hF hn
  have hd (d : ℝ) (hd : 0 ≤ d) :=
    (physical_prerequisites m.src m.dst
      (fun e => multiplier m.cell F d e * m.f e)
      (fun e => multiplier m.cell F d e * m.r e)
      (fun e => mul_pos (liftIncrement_pos m.cell F d hd e) (m.fpos e))
      (fun e => mul_pos (liftIncrement_pos m.cell F d hd e) (m.rpos e))
      m.connected).1
  have hraw := (gapFactor_ne_zero_iff_readings_ne m.src m.dst m.cell m.f m.r F m.θ
    (ne_of_gt m.θpos) (hd 1 (by norm_num)) (hd 2 (by norm_num))).mp (hg F hF hn)
  have hbase : m.reading 0 ≠ 0 := by
    rw [PhysicalTwoPort.reading,baseline_reading]
    exact mul_ne_zero (ne_of_gt m.θpos)
      (ne_of_gt (physical_prerequisites m.src m.dst m.f m.r m.fpos m.rpos m.connected).2.2.2)
  change m.reading (liftIncrement m.cell F 1) / m.reading 0 ≠
    m.reading (liftIncrement m.cell F 2) / m.reading 0
  change m.reading (liftIncrement m.cell F 1) ≠ m.reading (liftIncrement m.cell F 2) at hraw
  exact fun h => hraw ((div_left_inj₀ hbase).mp h)

/-- The polynomial factors whose nonvanishing defines the admissible set. -/
def factors (src dst : E → Fin (n + 1)) (cell : Fin 5 → E) :
    GapIndex → RatePolynomial E := fun F => gapFactor src dst cell F.val

/-- The parameter locus where every required guard is nonzero. -/
def goodSet (src dst : E → Fin (n + 1)) (cell : Fin 5 → E) :
    Set (E × Bool → ℝ) := positiveGoodSet (factors src dst cell)

theorem guard_count : Fintype.card GapIndex = 14 := by
  simpa using family29_nonempty_count

/-- Algebraic nonzero witnesses can lie on a boundary with zero rates. The
finite nonzero polynomial product yields a nonempty open positive locus. -/
theorem nonempty_open_of_boundary_witnesses (src dst : E → Fin (n + 1))
    (cell : Fin 5 → E)
    (hw : ∀ F : GapIndex, ∃ x : E × Bool → ℝ,
      MvPolynomial.eval x (gapFactor src dst cell F.val) ≠ 0) :
    IsOpen (goodSet src dst cell) ∧ (goodSet src dst cell).Nonempty :=
  nonempty_open_positive_locus (factors src dst cell) hw

/-- Nonzero polynomial witnesses imply strictly positive nonvanishing
arbitrarily near EVERY nonnegative rate assignment. This proves the positive
perturbation step by the polynomial-box lemma, without a continuity assumption
or a supplied positive witness. -/
theorem arbitrarily_near_nonnegative (src dst : E → Fin (n + 1))
    (cell : Fin 5 → E)
    (hw : ∀ F : GapIndex, ∃ x : E × Bool → ℝ,
      MvPolynomial.eval x (gapFactor src dst cell F.val) ≠ 0)
    (x : E × Bool → ℝ) (hx : ∀ e, 0 ≤ x e) (ε : ℝ) (hε : 0 < ε) :
    ∃ y ∈ goodSet src dst cell, dist x y < ε := by
  obtain ⟨y,hy,hg⟩ := simultaneous_nonvanishing_in_box Finset.univ
    (factors src dst cell) (fun F _ => hw F)
    (fun e => Set.Ioo (x e) (x e + ε))
    (fun e => Set.Ioo_infinite (by linarith))
  refine ⟨y,⟨fun e => lt_of_le_of_lt (hx e) (hy e).1,fun F => hg F (by simp)⟩,?_⟩
  apply (dist_pi_lt_iff hε).mpr
  intro e
  rw [Real.dist_eq,abs_of_nonpos (by linarith [(hy e).1])]
  linarith [(hy e).2]

/-- Euclidean density relative to the positive rate orthant follows from
the same nonzero polynomial factors. -/
theorem positive_orthant_subset_closure (src dst : E → Fin (n + 1))
    (cell : Fin 5 → E)
    (hw : ∀ F : GapIndex, ∃ x : E × Bool → ℝ,
      MvPolynomial.eval x (gapFactor src dst cell F.val) ≠ 0) :
    {x : E × Bool → ℝ | ∀ e, 0 < x e} ⊆ closure (goodSet src dst cell) := by
  intro x hx
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  exact arbitrarily_near_nonnegative src dst cell hw x (fun e => (hx e).le) ε hε

end
end CXS6106n.TwoPortGapPolynomials

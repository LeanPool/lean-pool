/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.IntLaws
public import LeanPool.FPPFluctuations.Lattice.IntEpiProps
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.MeasureTheory.Constructions.Pi
import LeanPool.FPPFluctuations.Lattice.IntLimitGeom.Discrete
import LeanPool.FPPFluctuations.Lattice.IntLimitGeom.Field
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import Mathlib.Algebra.Order.Round
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Topology.Metrizable.Urysohn

/-!
Symmetries and independence of intrinsic strip epigraph laws. The translation
and half-turn phases vanish as the grid spacing tends to zero, as used in
intrinsic.tex, lines 220, 395–397, 458, 499 and 537.
-/

public section

open CurvatureVariance CurvatureVariance.Infra.FPP Filter MeasureTheory ProbabilityTheory Set
open TopologicalSpace
open scoped NNReal ENNReal Topology

namespace FPPLattice

private noncomputable def int_limitGeom_dirac (d : ℝ) : ProbabilityMeasure ℝ :=
  ⟨Measure.dirac d, inferInstance⟩

private theorem int_limitGeom_continuous_dirac : Continuous int_limitGeom_dirac := by
  rw [continuous_iff_continuousAt]
  intro d
  apply ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
  intro f
  change Tendsto (fun x => ∫⁻ y, (f y : ℝ≥0∞) ∂Measure.dirac x) (𝓝 d)
    (𝓝 (∫⁻ y, (f y : ℝ≥0∞) ∂Measure.dirac d))
  simp only [lintegral_dirac]
  exact (ENNReal.continuous_coe.comp f.continuous).continuousAt

/-- Weak convergence is preserved by simultaneous endpoint translations whose offsets converge. -/
private theorem int_limitGeom_tendsto_translate {D : ℕ → ℝ} {d : ℝ}
    (hD : Tendsto D atTop (𝓝 d)) {ν : ℕ → ProbabilityMeasure intEpiSpace}
    {L : ProbabilityMeasure intEpiSpace} (hν : Tendsto ν atTop (𝓝 L)) :
    Tendsto (fun j => (ν j).map (intTranslateEpi (D j))) atTop
      (𝓝 (L.map (intTranslateEpi d))) := by
  let act : ℝ × intEpiSpace → intEpiSpace := fun p => intTranslateEpi p.1 p.2
  have heq (x : ℝ) (M : ProbabilityMeasure intEpiSpace) :
      ((int_limitGeom_dirac x).prod M).map act = M.map (intTranslateEpi x) := by
    apply Subtype.ext
    change ((Measure.dirac x).prod (M : Measure intEpiSpace)).map act =
      (M : Measure intEpiSpace).map (intTranslateEpi x)
    rw [Measure.dirac_prod, Measure.map_map int_continuous_translateEpi_prod.measurable
      measurable_prodMk_left]
    rfl
  have hp : Tendsto (fun j => (int_limitGeom_dirac (D j)).prod (ν j)) atTop
      (𝓝 ((int_limitGeom_dirac d).prod L)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      ((int_limitGeom_continuous_dirac.continuousAt.tendsto.comp hD).prodMk_nhds hν)
  have ha : Continuous act := int_continuous_translateEpi_prod
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp ha
  simpa only [heq] using hm

private theorem int_limitGeom_translate_zero : intTranslateEpi 0 = id := by
  funext K
  apply NonemptyCompacts.ext
  rw [int_translateEpi_carrier]
  have hmap : OnePoint.map (fun p : ℝ × ℝ × ℝ => (p.1 + 0, p.2.1 + 0, p.2.2)) = id := by
    funext p
    induction p using OnePoint.rec with
    | infty => rfl
    | coe p =>
        rcases p with ⟨x, y, z⟩
        change (((x + 0, y + 0, z) : ℝ × ℝ × ℝ) : OnePoint (ℝ × ℝ × ℝ)) = ↑(x, y, z)
        rw [add_zero, add_zero]
  rw [hmap, image_id]
  rfl

private theorem int_limitGeom_map_translate_zero (M : ProbabilityMeasure intEpiSpace) :
    M.map (intTranslateEpi 0) = M := by
  apply Subtype.ext
  change (M : Measure intEpiSpace).map (intTranslateEpi 0) = M
  rw [int_limitGeom_translate_zero, Measure.map_id]

private theorem int_limitGeom_tendsto_round_error {w : ℕ → ℝ} (hw : ∀ j, 0 < w j)
    (hwidth : Tendsto w atTop atTop) (x : ℕ → ℝ) :
    Tendsto (fun j => ((round (x j) : ℝ) - x j) / w j) atTop (𝓝 0) := by
  have hb : Tendsto (fun j => (1 / 2 : ℝ) / w j) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hwidth).const_mul (1 / 2 : ℝ)
  apply squeeze_zero_norm _ hb
  intro j
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hw j), abs_sub_comm]
  exact div_le_div_of_nonneg_right (abs_sub_round _) (hw j).le

private theorem int_limitGeom_tendsto_rounded_offset {w : ℕ → ℝ} (hw : ∀ j, 0 < w j)
    (hwidth : Tendsto w atTop atTop) (d : ℝ) :
    Tendsto (fun j => (round (d * w j) : ℝ) / w j) atTop (𝓝 d) := by
  have h := (int_limitGeom_tendsto_round_error hw hwidth (fun j => d * w j)).const_add d
  rw [add_zero] at h
  refine h.congr fun j => ?_
  rw [sub_div, mul_div_cancel_right₀ _ (hw j).ne']
  ring

theorem int_limit_epi_symmetries
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (n N : ℕ → ℕ) (t : ℕ → ℝ)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (hwidth : Tendsto (fun j => scaleR μ (n j) (t j) ^ 2) atTop atTop)
    (L : ProbabilityMeasure intEpiSpace) (Ldisc : ℕ → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j, (Ldisc j : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (N j)))
    (hlim : Tendsto Ldisc atTop (𝓝 L)) :
    (∀ d : ℝ, (L : Measure intEpiSpace).map (intTranslateEpi d) = L) ∧
      (L : Measure intEpiSpace).map intReverseEpi = L := by
  let q (j : ℕ) := scaleR μ (n j) (t j)
  let w (j : ℕ) := q j ^ 2
  let b (j : ℕ) := symmSecant μ (t j) (w j / n j)
  have hw (j : ℕ) : 0 < w j := sq_pos_of_pos (hq j)
  have hgrid (j : ℕ) : (Ldisc j : Measure intEpiSpace) =
      P.map (intGridEpi μ (t j) (b j) (q j) (w j) (hq j) (hw j) 0 (N j)) := hmap j
  constructor
  · intro d
    let D (j : ℕ) : ℝ := (round (d * w j) : ℝ) / w j
    have hD : Tendsto D atTop (𝓝 d) := int_limitGeom_tendsto_rounded_offset hw hwidth d
    have hsame (j : ℕ) : (Ldisc j).map (intTranslateEpi (D j)) = Ldisc j := by
      apply Subtype.ext
      change (Ldisc j : Measure intEpiSpace).map (intTranslateEpi (D j)) = Ldisc j
      rw [hgrid j]
      simpa only [D, add_zero, Int.cast_zero, mul_zero, sub_zero] using
        (int_map_gridEpi_add F P hP μ (t j) (b j) (q j) (w j) (hq j) (hw j)
          0 (N j) 0 (round (d * w j))).symm
    have hmove := (int_limitGeom_tendsto_translate hD hlim).congr hsame
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hmove hlim)
  · let D (j : ℕ) : ℝ := ((round (t j * (N j : ℝ)) : ℝ) - t j * (N j : ℝ)) / w j
    have hD : Tendsto D atTop (𝓝 0) :=
      int_limitGeom_tendsto_round_error hw hwidth (fun j => t j * (N j : ℝ))
    have hrev : Tendsto (fun j => (Ldisc j).map intReverseEpi) atTop (𝓝 (L.map intReverseEpi)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim int_continuous_reverseEpi
    have hsame (j : ℕ) :
        ((Ldisc j).map intReverseEpi).map (intTranslateEpi (D j)) = Ldisc j := by
      apply Subtype.ext
      change ((Ldisc j : Measure intEpiSpace).map intReverseEpi).map (intTranslateEpi (D j)) =
        Ldisc j
      rw [hgrid j]
      exact int_map_gridEpi_reverse F P hP μ (t j) (b j) (q j) (w j) (hq j) (hw j)
        (N j) (round (t j * (N j : ℝ)))
    have hmove := (int_limitGeom_tendsto_translate hD hrev).congr hsame
    rw [int_limitGeom_map_translate_zero] at hmove
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hmove hlim)

theorem int_tendsto_translated_strip_law
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (n N : ℕ → ℕ) (t : ℕ → ℝ) (a : ℕ → ℤ)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (hwidth : Tendsto (fun j => scaleR μ (n j) (t j) ^ 2) atTop atTop)
    (L : ProbabilityMeasure intEpiSpace) (Ldisc Lshift : ℕ → ProbabilityMeasure intEpiSpace)
    (hmap : ∀ j, (Ldisc j : Measure intEpiSpace) =
      P.map (intNaturalEpi μ (n j) (t j) (hq j) (N j)))
    (hshift : ∀ j, (Lshift j : Measure intEpiSpace) =
      let q := scaleR μ (n j) (t j)
      let w := q ^ 2
      P.map (intGridEpi μ (t j) (symmSecant μ (t j) (w / n j)) q w
        (hq j) (sq_pos_of_pos (hq j)) (a j) (a j + N j)))
    (hlim : Tendsto Ldisc atTop (𝓝 L)) :
    Tendsto Lshift atTop (𝓝 L) := by
  let q (j : ℕ) := scaleR μ (n j) (t j)
  let w (j : ℕ) := q j ^ 2
  let b (j : ℕ) := symmSecant μ (t j) (w j / n j)
  let D (j : ℕ) : ℝ := ((round (t j * (a j : ℝ)) : ℝ) - t j * (a j : ℝ)) / w j
  have hw (j : ℕ) : 0 < w j := sq_pos_of_pos (hq j)
  have hD : Tendsto D atTop (𝓝 0) :=
    int_limitGeom_tendsto_round_error hw hwidth (fun j => t j * (a j : ℝ))
  have hsame (j : ℕ) : (Ldisc j).map (intTranslateEpi (D j)) = Lshift j := by
    apply Subtype.ext
    change (Ldisc j : Measure intEpiSpace).map (intTranslateEpi (D j)) = Lshift j
    rw [hmap j, hshift j]
    change (P.map (intGridEpi μ (t j) (b j) (q j) (w j) (hq j) (hw j) 0 (N j))).map
      (intTranslateEpi (D j)) = _
    simpa only [D, zero_add, add_comm (N j : ℤ) (a j)] using
      (int_map_gridEpi_add F P hP μ (t j) (b j) (q j) (w j) (hq j) (hw j)
        0 (N j) (a j) (round (t j * (a j : ℝ)))).symm
  have hmove := (int_limitGeom_tendsto_translate hD hlim).congr hsame
  rwa [int_limitGeom_map_translate_zero] at hmove

theorem int_gridEpi_joint_law
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b q w : ℝ) (hq : 0 < q) (hw : 0 < w)
    (k : ℕ) (a N : Fin k → ℤ)
    (hdisj : Pairwise fun i j => N i ≤ a j ∨ N j ≤ a i) :
    P.map (fun ω i => intGridEpi μ t b q w hq hw (a i) (N i) ω) =
      Measure.pi (fun i => P.map (intGridEpi μ t b q w hq hw (a i) (N i))) := by
  have h := (iIndepFun_stripTime F P hP a N hdisj).comp
    (fun i => intFieldEpi μ t b q w hw (a i) (N i))
    (fun i => int_measurable_fieldEpi μ t b q w hq hw (a i) (N i))
  exact (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (int_measurable_gridEpi μ t b q w hq hw (a i) (N i)).aemeasurable)).mp h

end FPPLattice

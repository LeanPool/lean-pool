/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ApTight.Kernel
import LeanPool.FPPFluctuations.Lattice.ApTight.Global
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.Linarith

/-! The smooth endpoint penalty, its coercivity, and attainment on the two endpoint grids. -/

@[expose] public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

/-- The smooth endpoint penalty. -/
noncomputable def aperturePenalty (M lam x : ℝ) : ℝ :=
  M * Real.sqrt (lam ^ 2 + x ^ 2)

/-- The normalized pair cost with the two smooth penalties. -/
noncomputable def ApertureChart.penaltyPair (c : ApertureChart) (μ : PtNorm 1) (N : ℤ)
    (M lam : ℝ) (ω : Config 1) (z : EuclideanSpace ℝ (Fin 2)) (i j : ℤ) : EReal :=
  c.stripKernel μ N ω i j +
    ((aperturePenalty M lam ((c.coords μ (vtx 0 i)).2 - z 0) +
      aperturePenalty M lam ((c.coords μ (vtx N j)).2 - z 1) : ℝ) : EReal)

/-- Equation moll, as an EReal infimum for every field. -/
noncomputable def ApertureChart.penalized (c : ApertureChart) (μ : PtNorm 1) (N : ℤ)
    (M lam : ℝ) (ω : Config 1) (z : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ⨅ i : ℤ, ⨅ j : ℤ, c.penaltyPair μ N M lam ω z i j

theorem aperturePenalty_nonneg {M : ℝ} (hM : 0 ≤ M) (lam x : ℝ) :
    0 ≤ aperturePenalty M lam x :=
  mul_nonneg hM (Real.sqrt_nonneg _)

theorem aperturePenalty_mul_abs_le {M : ℝ} (hM : 0 ≤ M) (lam x : ℝ) :
    M * |x| ≤ aperturePenalty M lam x := by
  apply mul_le_mul_of_nonneg_left _ hM
  rw [← Real.sqrt_sq_eq_abs x]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg lam))

theorem aperturePenalty_le_mul_add_abs {M lam : ℝ} (hM : 0 ≤ M) (hlam : 0 ≤ lam) (x : ℝ) :
    aperturePenalty M lam x ≤ M * (lam + |x|) := by
  apply mul_le_mul_of_nonneg_left _ hM
  rw [Real.sqrt_le_left (add_nonneg hlam (abs_nonneg x))]
  nlinarith only [sq_abs x, mul_nonneg hlam (abs_nonneg x)]

theorem aperturePenalty_abs_sub_le {M : ℝ} (hM : 0 ≤ M) (lam x y : ℝ) :
    |aperturePenalty M lam x - aperturePenalty M lam y| ≤ M * |x - y| := by
  rw [aperturePenalty, aperturePenalty, ← mul_sub, abs_mul, abs_of_nonneg hM]
  apply mul_le_mul_of_nonneg_left _ hM
  rw [← apGeom_pt2_norm, ← apGeom_pt2_norm]
  have he : pt2 lam x - pt2 lam y = pt2 0 (x - y) := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · exact sub_self lam
    · apply PiLp.ext
      intro i
      change x - y = x - y
      rfl
  simpa only [he, apGeom_pt2_norm, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add,
    Real.sqrt_sq_eq_abs] using abs_norm_sub_norm_le (pt2 lam x) (pt2 lam y)

theorem aperture_center_apply_abs_le_norm (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |z i| ≤ ‖z‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) z i

theorem ApertureChart.penaltyPair_eq_coe (c : ApertureChart) (μ : PtNorm 1) {N : ℤ}
    (hN : 2 ≤ N) (M lam : ℝ) (ω : Config 1) (z : EuclideanSpace ℝ (Fin 2)) (i j : ℤ) :
    c.penaltyPair μ N M lam ω z i j =
      ((c.stripKernel μ N ω i j).toReal +
        (aperturePenalty M lam ((c.coords μ (vtx 0 i)).2 - z 0) +
          aperturePenalty M lam ((c.coords μ (vtx N j)).2 - z 1)) : ℝ) := by
  rw [ApertureChart.penaltyPair, c.stripKernel_eq_coe_reduced μ hN, ← EReal.coe_add,
    EReal.toReal_coe]

theorem ApertureChart.measurable_real_stripKernel (c : ApertureChart) (μ : PtNorm 1)
    {N : ℤ} (hN : 2 ≤ N) (i j : ℤ) :
    Measurable fun ω => (c.stripKernel μ N ω i j).toReal := by
  simp only [c.stripKernel_eq_coe_reduced μ hN, EReal.toReal_coe, ApertureChart.reduced]
  exact ((measurable_stripTime 0 N _ _).ennreal_toReal.sub_const _).div_const _

theorem ApertureChart.measurable_penalized_toReal (c : ApertureChart) (μ : PtNorm 1)
    {N : ℤ} (hN : 2 ≤ N) (M lam : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    Measurable fun ω => (c.penalized μ N M lam ω z).toReal := by
  apply measurable_ereal_toReal.comp
  unfold ApertureChart.penalized
  refine Measurable.iInf fun i => Measurable.iInf fun j => ?_
  simp only [c.penaltyPair_eq_coe μ hN]
  exact measurable_coe_real_ereal.comp ((c.measurable_real_stripKernel μ hN i j).add_const _)

theorem ApertureChart.penalized_le_penaltyPair (c : ApertureChart) (μ : PtNorm 1) (N : ℤ)
    (M lam : ℝ) (ω : Config 1) (z : EuclideanSpace ℝ (Fin 2)) (i j : ℤ) :
    c.penalized μ N M lam ω z ≤ c.penaltyPair μ N M lam ω z i j :=
  (iInf_le (fun k : ℤ => ⨅ l : ℤ, c.penaltyPair μ N M lam ω z k l) i).trans
    (iInf_le (fun l : ℤ => c.penaltyPair μ N M lam ω z i l) j)

theorem ApertureChart.real_penaltyPair_lower (c : ApertureChart) (μ : PtNorm 1) {N : ℤ}
    (hN : 2 ≤ N) {g D M : ℝ} (hg : 0 ≤ g) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (lam : ℝ) {ω : Config 1} (hω : c.kernelDeficit μ N g ω ≤ (D : EReal))
    (z : EuclideanSpace ℝ (Fin 2)) (i j : ℤ) :
    (M - 1 / 4) * (|(c.coords μ (vtx 0 i)).2| + |(c.coords μ (vtx N j)).2|) -
        (D + M * (|z 0| + |z 1|)) ≤ (c.penaltyPair μ N M lam ω z i j).toReal := by
  have hk := (c.kernelDeficit_le_iff μ hN g ω hD).mp hω i j
  have hg' := mul_nonneg hg (abs_nonneg ((c.coords μ (vtx N j)).2 - (c.coords μ (vtx 0 i)).2))
  rw [c.penaltyPair_eq_coe μ hN, EReal.toReal_coe,
    c.stripKernel_eq_coe_reduced μ hN, EReal.toReal_coe]
  let X := (c.coords μ (vtx 0 i)).2
  let Y := (c.coords μ (vtx N j)).2
  have hx : |X| - |z 0| ≤ |X - z 0| := by
    have hx := abs_add_le (X - z 0) (z 0)
    rw [sub_add_cancel] at hx
    exact sub_le_iff_le_add.mpr hx
  have hy : |Y| - |z 1| ≤ |Y - z 1| := by
    have hy := abs_add_le (Y - z 1) (z 1)
    rw [sub_add_cancel] at hy
    exact sub_le_iff_le_add.mpr hy
  have hx' := (mul_le_mul_of_nonneg_left hx hM).trans (aperturePenalty_mul_abs_le hM lam _)
  have hy' := (mul_le_mul_of_nonneg_left hy hM).trans (aperturePenalty_mul_abs_le hM lam _)
  change (M - 1 / 4) * (|X| + |Y|) - (D + M * (|z 0| + |z 1|)) ≤
    _ + (aperturePenalty M lam (X - z 0) + aperturePenalty M lam (Y - z 1))
  change g * |Y - X| - (|X| + |Y|) / 4 - D ≤ _ at hk
  change 0 ≤ g * |Y - X| at hg'
  linarith only [hk, hg', hx', hy']

/-- Coordinates on the two faces are affine functions of the integer heights. -/
theorem aperture_face_coord (c : ApertureChart) (μ : PtNorm 1) (N i : ℤ) :
    (c.coords μ (vtx N i)).2 = ((i : ℝ) - c.slope * N) / c.width μ := rfl

private theorem aperture_face_finite (c : ApertureChart) (μ : PtNorm 1) (N : ℤ) (R : ℝ) :
    {i : ℤ | |(c.coords μ (vtx N i)).2| ≤ R}.Finite := by
  let A := R * c.width μ
  let b := c.slope * (N : ℝ)
  refine (Set.finite_Icc ⌊b - A⌋ ⌈b + A⌉).subset ?_
  intro i hi
  change |(c.coords μ (vtx N i)).2| ≤ R at hi
  rw [aperture_face_coord, abs_div, abs_of_pos (c.width_pos μ), div_le_iff₀ (c.width_pos μ)] at hi
  have h := abs_le.mp hi
  have hlo : b - A ≤ (i : ℝ) := by dsimp [b, A]; linarith only [h.1]
  have hhi : (i : ℝ) ≤ b + A := by dsimp [b, A]; linarith only [h.2]
  exact ⟨Int.cast_le.mp ((Int.floor_le _).trans hlo),
    Int.cast_le.mp (hhi.trans (Int.le_ceil _))⟩

theorem ApertureChart.exists_penaltyPair_eq_penalized (c : ApertureChart) (μ : PtNorm 1)
    {N : ℤ} (hN : 2 ≤ N) {g D M : ℝ} (hg : 0 ≤ g) (hD : 0 ≤ D) (hM : 1 ≤ M)
    (lam : ℝ) {ω : Config 1} (hω : c.kernelDeficit μ N g ω ≤ (D : EReal))
    (z : EuclideanSpace ℝ (Fin 2)) :
    ∃ i j : ℤ, c.penalized μ N M lam ω z =
      ((c.penaltyPair μ N M lam ω z i j).toReal : EReal) ∧
      c.penaltyPair μ N M lam ω z i j = c.penalized μ N M lam ω z := by
  let f (p : ℤ × ℤ) := (c.penaltyPair μ N M lam ω z p.1 p.2).toReal
  let A : Set (ℤ × ℤ) := {p | f p ≤ f (0, 0)}
  let R := (f (0, 0) + (D + M * (|z 0| + |z 1|))) / (M - 1 / 4)
  have hR : A.Finite := by
    refine ((aperture_face_finite c μ 0 R).prod (aperture_face_finite c μ N R)).subset ?_
    intro ⟨i, j⟩ hp
    have hb := c.real_penaltyPair_lower μ hN hg hD (zero_le_one.trans hM) lam hω z i j
    have hp' : f (i, j) ≤ f (0, 0) := hp
    have hs : |(c.coords μ (vtx 0 i)).2| + |(c.coords μ (vtx N j)).2| ≤ R :=
      (le_div_iff₀ (by linarith only [hM])).2 (by dsimp [f] at hp'; linarith only [hb, hp'])
    exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hs,
      (le_add_of_nonneg_left (abs_nonneg _)).trans hs⟩
  obtain ⟨⟨i, j⟩, hij, hmin⟩ := Set.exists_min_image A f hR ⟨(0, 0), show f (0, 0) ≤ f (0,
    0) from le_rfl⟩
  have hle (p : ℤ × ℤ) : f (i, j) ≤ f p := by
    by_cases hp : p ∈ A
    · exact hmin p hp
    · exact (show f (i, j) ≤ f (0, 0) from hij).trans (le_of_not_ge hp)
  have he (i j : ℤ) : c.penaltyPair μ N M lam ω z i j = (f (i, j) : EReal) := by
    unfold f
    rw [c.penaltyPair_eq_coe μ hN, EReal.toReal_coe]
  have hInf : c.penalized μ N M lam ω z = (f (i, j) : EReal) := by
    refine le_antisymm ((c.penalized_le_penaltyPair μ N M lam ω z i j).trans_eq (he i j)) ?_
    exact le_iInf₂ fun k l => (EReal.coe_le_coe_iff.mpr (hle (k, l))).trans_eq (he k l).symm
  exact ⟨i, j, hInf, (he i j).trans hInf.symm⟩

end FPPLattice

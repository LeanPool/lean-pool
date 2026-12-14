/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ApTight.Penalty
public import LeanPool.FPPFluctuations.Lattice.ScBalShift.Defs
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPFluctuations.Lattice.ApGeom.Width

/-! The two shifted offers and their infimum, as in aperture.tex lines 549–553. -/

public section

namespace FPPLattice

open CurvatureVariance

/-- A two-offer pair cost in the normalization of (two). -/
@[expose] noncomputable def ApertureChart.twoOffer (c : ApertureChart) (μ : PtNorm 1) (N : ℤ)
    (M lam ρ r : ℝ) (ω : Config 1) (z : EuclideanSpace ℝ (Fin 2)) (typ : Bool) (i j : ℤ) : EReal :=
  let X := (c.coords μ (vtx 0 i)).2 - z 0
  let Y := (c.coords μ (vtx N j)).2 - z 1
  c.stripKernel μ N ω i j + (((if typ then aperturePenalty M lam (X + ρ) else
    aperturePenalty M lam (X - ρ) + 2 * ρ * r) + aperturePenalty M lam Y : ℝ) : EReal)

/-- Minimum aperture cost over both entry offers and all endpoint heights. -/
@[expose] noncomputable def ApertureChart.twoMin (c : ApertureChart) (μ : PtNorm 1) (N : ℤ)
    (M lam ρ r : ℝ) (ω : Config 1) (z : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ⨅ typ : Bool, ⨅ i : ℤ, ⨅ j : ℤ, c.twoOffer μ N M lam ρ r ω z typ i j

/-- The scaled-strip coordinates for an aperture chart of integral length. -/
@[expose] noncomputable def ApertureRecordSeq.balanceFrame {P : MeasureTheory.Measure (Config 1)}
    {μ : PtNorm 1} {t₀ : ℝ} (S : ApertureRecordSeq P μ t₀)
    (hQ : ∀ j, 0 < S.Q j) (j : ℕ) : ScStripFrame :=
  ⟨S.n j, S.one_le j, (S.chart hQ j).slope, S.Q j, hQ j⟩

private theorem aperture_width_div_length (c : ApertureChart) (μ : PtNorm 1) :
    c.width μ / c.length = c.widthSlope μ := by
  unfold ApertureChart.width
  exact mul_div_cancel_left₀ _ c.length_pos.ne'

theorem aperture_balance_width {P : MeasureTheory.Measure (Config 1)} {μ : PtNorm 1} {t₀ : ℝ}
    (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j) (j : ℕ) :
    (S.balanceFrame hQ j).width μ = (S.chart hQ j).width μ := by
  let c := S.chart hQ j
  change scWidth μ c.length c.slope c.Q = c.width μ
  symm
  apply scWidth_unique μ c.length_pos c.Q_pos c.slope _ (c.width_pos μ)
  rw [aperture_width_div_length, ApertureChart.widthSlope,
    (symWidth_spec μ c.slope (div_pos c.Q_pos c.length_pos)).2,
    mul_div_cancel₀ _ c.length_pos.ne']

private theorem aperture_balance_secant {P : MeasureTheory.Measure (Config 1)}
    {μ : PtNorm 1} {t₀ : ℝ} (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j) (j : ℕ) :
    (S.balanceFrame hQ j).secant μ = (S.chart hQ j).secant μ := by
  unfold ScStripFrame.secant ApertureChart.secant
  rw [aperture_balance_width]
  change symmSecant μ _ ((S.chart hQ j).width μ / (S.chart hQ j).length) = _
  rw [aperture_width_div_length]
  rfl

theorem aperture_balance_startHeight {P : MeasureTheory.Measure (Config 1)}
    {μ : PtNorm 1} {t₀ : ℝ} (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j)
    (j : ℕ) (i : ℤ) :
    (S.balanceFrame hQ j).startHeight μ i = ((S.chart hQ j).coords μ (vtx 0 i)).2 := by
  rw [ScStripFrame.startHeight, aperture_balance_width, aperture_face_coord]
  simp only [Int.cast_zero, mul_zero, sub_zero]

theorem aperture_balance_endHeight {P : MeasureTheory.Measure (Config 1)}
    {μ : PtNorm 1} {t₀ : ℝ} (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j)
    (j N : ℕ) (k : ℤ) :
    (S.balanceFrame hQ j).endHeight μ N k = ((S.chart hQ j).coords μ (vtx N k)).2 := by
  rw [ScStripFrame.endHeight, aperture_balance_width, aperture_face_coord]
  rfl

private theorem aperture_balance_linear {P : MeasureTheory.Measure (Config 1)}
    {μ : PtNorm 1} {t₀ : ℝ} (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j)
    (j N : ℕ) (i k : ℤ) :
    scLinear μ (S.balanceFrame hQ j).t ((S.balanceFrame hQ j).secant μ) (vtx N (k - i)) =
      (S.chart hQ j).linear μ ((S.chart hQ j).secant μ) (vtx 0 i) (vtx N k) := by
  rw [aperture_balance_secant]
  simp only [scLinear, ApertureChart.linear, vtx, vtxY, Int.cast_sub, Int.cast_zero, sub_zero]
  rfl

theorem aperture_balance_freeKernel {P : MeasureTheory.Measure (Config 1)}
    {μ : PtNorm 1} {t₀ : ℝ} (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j)
    (j N : ℕ) (ω : Config 1) (i k : ℤ) :
    (S.balanceFrame hQ j).freeKernel μ 0 N ω i k = (S.chart hQ j).freeKernel μ N ω i k := by
  have hd : vtx (N : ℤ) k - vtx 0 i = vtx N (k - i) := by
    ext l <;> simp [vtx]
  simp only [ScStripFrame.freeKernel, ScStripFrame.reduced, zero_add, hd,
    aperture_balance_linear, ApertureChart.freeKernel, ApertureChart.reduced]
  rfl

private theorem aperture_balance_stripKernel {P : MeasureTheory.Measure (Config 1)}
    {μ : PtNorm 1} {t₀ : ℝ} (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j)
    (j N : ℕ) (ω : Config 1) (i k : ℤ) :
    (S.balanceFrame hQ j).stripKernel μ 0 N ω i k = (S.chart hQ j).stripKernel μ N ω i k := by
  simp only [ScStripFrame.stripKernel, Prod.fst_zero, zero_add, aperture_balance_linear,
    ApertureChart.stripKernel]
  rfl

theorem aperture_balance_penalized {P : MeasureTheory.Measure (Config 1)}
    {μ : PtNorm 1} {t₀ : ℝ} (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j)
    (j N : ℕ) (M lam : ℝ) (ω : Config 1) (z : EuclideanSpace ℝ (Fin 2)) :
    (S.balanceFrame hQ j).penalized μ 0 N ((S.balanceFrame hQ j).penalty μ (.symm M) lam) ω z =
      (S.chart hQ j).penalized μ N M lam ω z := by
  simp only [ScStripFrame.penalized, ScStripFrame.penaltyPair, ScStripFrame.penalty, scPenSym,
    aperture_balance_stripKernel, aperture_balance_startHeight, aperture_balance_endHeight,
    ApertureChart.penalized, ApertureChart.penaltyPair, aperturePenalty]

theorem aperture_balance_twoOffer {P : MeasureTheory.Measure (Config 1)}
    {μ : PtNorm 1} {t₀ : ℝ} (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j)
    (j N : ℕ) (M lam ρ r : ℝ) (ω : Config 1) (z : EuclideanSpace ℝ (Fin 2))
    (typ : Bool) (i k : ℤ) :
    (S.balanceFrame hQ j).twoOffer μ N ((S.balanceFrame hQ j).penalty μ (.symm M) lam)
        ρ r ω z typ i k = (S.chart hQ j).twoOffer μ N M lam ρ r ω z typ i k := by
  simp only [ScStripFrame.twoOffer, ScStripFrame.penalty, scPenSym, aperture_balance_stripKernel,
    aperture_balance_startHeight, aperture_balance_endHeight, ApertureChart.twoOffer,
      aperturePenalty]

theorem aperture_balance_twoMin {P : MeasureTheory.Measure (Config 1)}
    {μ : PtNorm 1} {t₀ : ℝ} (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j)
    (j N : ℕ) (M lam ρ r : ℝ) (ω : Config 1) (z : EuclideanSpace ℝ (Fin 2)) :
    (S.balanceFrame hQ j).twoMin μ N ((S.balanceFrame hQ j).penalty μ (.symm M) lam) ρ r ω z =
      (S.chart hQ j).twoMin μ N M lam ρ r ω z := by
  simp only [ScStripFrame.twoMin, ApertureChart.twoMin, aperture_balance_twoOffer]

end FPPLattice
